//! Schedule Nanoda's original check_declar over a fully parsed export.
//! Every slot is identified by the export's own name index. No new axioms are made.
use nanoda_lib::env::{Declar, ReducibilityHint::Regular};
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

fn assert_name(export: &ExportFile, slot: usize, expected: &str) {
    let (key, _) = export.declars.get_index(slot).unwrap();
    export.with_ctx(|ctx| assert_eq!(format!("{:?}", ctx.debug_print(*key)), expected));
}

// Change only the height used to order delta reductions. Both hints are
// Regular, so the definition stays transparent. No type, value, safety flag
// or declaration kind is changed.
fn prioritize(export: &mut ExportFile, idx: usize, old: u32, new: u32) {
    match export.declars.get_index_mut(idx).unwrap().1 {
        Declar::Definition { hint, .. } => {
            assert_eq!(*hint, Regular(old));
            *hint = Regular(new);
        }
        _ => panic!("expected definition"),
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 4);
    let cfg = Config::try_from(Path::new(&args[1])).unwrap();
    assert!(cfg.use_stdin && cfg.unpermitted_axiom_hard_error && !cfg.unsafe_permit_all_axioms);
    assert!(cfg.nat_extension && cfg.string_extension);
    let workers: usize = args[3].parse().unwrap();
    assert!((1..=8).contains(&workers));
    let stack_mib: usize = std::env::var("HP3D_NANODA_STACK_MIB")
        .unwrap_or_else(|_| "1024".to_owned()).parse().unwrap();
    assert!((256..=8192).contains(&stack_mib));
    let stack_bytes = stack_mib * 1024 * 1024;
    let (mut export, skipped) = cfg.to_export_file().unwrap();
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
    if total == 555_567 {
        for (i, theorem, idx, def) in [
            (44315, "HP3D.Profile.Limit.D_eq", 11299, "HP3D.Profile.Stats.D"),
            (44320, "HP3D.Profile.Runs.Strip.Detour.Library.Affine.represents",
             11155, "HP3D.Profile.Stats.c"),
        ] {
            assert_name(&export, i, theorem);
            assert_name(&export, idx, def);
            if let Ok(pos) = todo.binary_search(&i) {
                let original = export.declars.get_index(idx).unwrap().1.clone();
                eprintln!("priority {i} {theorem} {idx} {def} 3 22");
                prioritize(&mut export, idx, 3, 22);
                check_batch(&export, &[i], 1, stack_bytes);
                prioritize(&mut export, idx, 22, 3);
                assert_eq!(export.declars.get_index(idx).unwrap().1, &original);
                eprintln!("restored {idx}");
                assert_eq!(todo.remove(pos), i);
            }
        }
        // For these list-polynomial identities, reduce List.sum/prod
        // (height 2) and foldl/foldr (1) before real addition/multiplication.
        let mut polynomial = Vec::new();
        for (i, suffix) in [
            (54010, "Poly.initial_eq"), (54020, "Poly.repairs_eq"),
            (54028, "Poly.forced_eq"), (54031, "Poly.caps_eq"),
            (54043, "Poly.last_eq"), (54082, "Pair.priced"),
            (54088, "Even.priced"), (54113, "Relay.transfer_eq"),
            (54129, "Relay.bypass_eq"), (54157, "Lateral.priced"),
        ] {
            assert_name(&export, i, &format!("HP3D.Profile.Local.Mask.{suffix}"));
            if let Ok(pos) = todo.binary_search(&i) {
                assert_eq!(todo.remove(pos), i);
                polynomial.push(i);
            }
        }
        if !polynomial.is_empty() {
            let mut saved = Vec::new();
            for (idx, op) in [(9978, "add"), (10579, "mul")] {
                let def = format!("_private.Mathlib.Basic.Real.Basic.0.Real.{op}");
                assert_name(&export, idx, &def);
                saved.push((idx, export.declars.get_index(idx).unwrap().1.clone()));
                eprintln!("priority {polynomial:?} {idx} {def} 21 0");
                prioritize(&mut export, idx, 21, 0);
            }
            check_batch(&export, &polynomial, 1, stack_bytes);
            for (idx, original) in saved {
                prioritize(&mut export, idx, 0, 21);
                assert_eq!(export.declars.get_index(idx).unwrap().1, &original);
                eprintln!("restored {idx}");
            }
        }
    }
    check_batch(&export, &todo, workers, stack_bytes);
    println!("complete {count}");
}
