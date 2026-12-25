//! Schedule Nanoda's original check_declar over a fully parsed export.
//! Every slot is identified by the export's own name index. No new axioms are made.
use nanoda_lib::{unique_hasher::UniqueHasher, util::{Config, ExportFile}};
use std::hash::{Hash, Hasher};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::thread;
use std::time::Instant;

fn check_batch(export: &ExportFile, todo: &[usize], workers: usize, stack_bytes: usize) {
    let next = AtomicUsize::new(0);
    let start = Instant::now();
    thread::scope(|scope| {
        for worker in 0..workers {
            let (next, start) = (&next, &start);
            thread::Builder::new()
                .name(format!("worker_{worker}"))
                .stack_size(stack_bytes)
                .spawn_scoped(scope, move || {
                    while let Some(&i) = todo.get(next.fetch_add(1, Relaxed)) {
                        let (name, d) = export.declars.get_index(i).unwrap();
                        let t = Instant::now();
                        eprintln!("begin {worker} {i} {}", start.elapsed().as_millis());
                        export.check_declar(d);
                        // Only a normal return authorizes a checkpoint for this slot.
                        println!("ok {i}");
                        if t.elapsed().as_secs() >= 10 {
                            export.with_ctx(|ctx| eprintln!("slow {worker} {i} {} {:?}",
                                t.elapsed().as_millis(), ctx.debug_print(*name)));
                        }
                    }
                })
                .unwrap();
        }
    });
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 4);
    let cfg = Config::try_from(Path::new(&args[1])).unwrap();
    assert!(cfg.use_stdin && cfg.unpermitted_axiom_hard_error && !cfg.unsafe_permit_all_axioms);
    assert!(cfg.nat_extension && cfg.string_extension);
    assert_eq!(cfg.permitted_axioms.as_ref().unwrap(), &["Classical.choice", "Quot.sound", "propext"]);
    let workers: usize = args[3].parse().unwrap();
    assert!((1..=8).contains(&workers));
    let stack_mib: usize = std::env::var("SQUARE_NANODA_STACK_MIB")
        .unwrap_or_else(|_| "1024".to_owned()).parse().unwrap();
    assert!((256..=8192).contains(&stack_mib));
    let stack_bytes = stack_mib * 1024 * 1024;
    let (export, skipped) = cfg.to_export_file().unwrap();
    assert!(skipped.is_empty());
    let total = export.declars.len();
    // The controller sends (name index as big-endian u32, previously checked flag).
    // Validate the order in full before allowing even one slot to be skipped.
    let plan = std::fs::read(&args[2]).unwrap();
    assert_eq!(plan.len(), total * 5);
    let mut todo = Vec::new();
    for (i, (key, item)) in export.declars.keys().zip(plan.chunks_exact(5)).enumerate() {
        let mut h = UniqueHasher::new();
        key.hash(&mut h);
        assert_eq!(h.finish(), u32::from_be_bytes(item[..4].try_into().unwrap()) as u64);
        match item[4] {
            0 => todo.push(i),
            1 => (),
            _ => panic!("invalid previous result"),
        }
    }
    let count = todo.len();
    println!("ready {total} {count}");
    eprintln!("stack_mib {stack_mib}");
    check_batch(&export, &todo, workers, stack_bytes);
    println!("complete {count}");
}
