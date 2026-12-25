# The middle connector in final word order

[The local insert](SUPPLY.md) is read from the slit to the east wall. The backbone traverses the insert in the opposite direction. Write $m=R/2$, $r=R-1$, $K$ for the guard length scale, $I$ for the insert duration and $L$ for the duration of the [sweep](POCKET.md) outside its rectangle. All positions here use the center of the third hexagon as origin, before the final translation into the hub.

## Translation and sweep

[FillInsert](TriAPX/FillInsert.lean) translates by $(m,R)$. The bounds on the insert give membership in the reserved rectangle, including the two endpoints $(m+c_A,r)$ and $(m+b',r)$ where $b'$ is the local east wall abscissa. The sweep starts one step to the right of the latter point. Its coverage theorem excludes every site in the rectangle. Join by this single step and reverse the path. The resulting route starts at $(-c_B,-r)$, ends at $(m+c_A,r)$, and lies in the closed hexagon of radius $r$.

The word clock puts the start of this route $K$ steps after the first B row finishes. The insert in final order starts another $L+1$ steps later, at the offset $o$ of the disk table. [SweepReading](TriAPX/SweepReading.lean) proves the full time and site change. If the local route at time $u$ reaches $z$, the absolute word time of $z+(m,R)$ is $o+I-u$.

## Disk and marker intervals

For a disk at local time $a$ of duration $\lambda$, the reflected start is $o+I-a-\lambda$. The index $s$ in the new reading uses $u=a+\lambda-s$. The disk table's interval bound ensures that its natural-number subtraction is exact. [SweepDisks](TriAPX/SweepDisks.lean) checks this equation for the generated start and proves that the direction bit switches. Translating the origin works for both upright and inverted placements. Every retained disk therefore has the trace of the translated placement in the specified orientation.

Let a lower marker with label $j$ have its first H at position $p$ before reversal. Its sockets occur at times $p-1$ and $p-1+4j+8$. The reflected first H is at $o+I-(p+4j+6)$, so subtracting one yields the exact socket time. [SweepMarkers](TriAPX/SweepMarkers.lean) checks the equation at every step, and proves that in final order **both visits use the same direction bit**, equal to the side flag. The lower and upper visits also use the same physical translation.

## Both leads

[SweepLeads](TriAPX/SweepLeads.lean) and [MiddlePath](TriAPX/MiddlePath.lean) add two vertical walks of length $K$. The first starts at $(-c_B,-r-K)$ and the second finishes at $(m+c_A,r+K)$. All their other sites except the two joins lie strictly outside the radius-$r$ hexagon. The leads are separated vertically. This constructs a single simple route of duration $K+(L+1+I)+K$, exactly the gap $G$ from the end of the first B row to the start of the second A row. Single.middleMark and Single.middleDisk transport the traces and their time bounds to this route.

The remaining geometric assembly must join the guard rows and three outer gaps to this connector, then translate to the hub and discharge the final sector and score conditions.
