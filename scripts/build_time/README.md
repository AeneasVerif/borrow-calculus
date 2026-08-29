# Build-time analysis tools

The Lean build is normally **critical-path bound**: the wall time tracks the
longest chain through the import DAG rather than the total amount of work, so
adding cores does nothing. The two things that help are shortening that chain
and making the modules on it cheaper.

These four tools exist to find where to do that. All are read-only except
`../simp-opt.py`, and all take paths relative to `lean/`.

Always measure before and after. Every claim below is a heuristic about how to
use the tools, not a fact about the current state of the development — that
changes with every commit, and only a fresh `dag.py` run tells you where the
time is today.

## `dag.py` — where the time actually goes

```
python3 scripts/build_time/dag.py <build.log> [--path] [--slack N] [--cut Mod Imported] [--set Mod Secs]
```

Reads per-module times from a `lake build` log and the import graph from the
working tree, then reports the time-weighted critical path, each module's slack,
and — with `--cut` and `--set` — the effect of a change without building it.

Produce the log with a **clean** build, since an incremental one reports no times
for cached modules:

```
cd lean && rm -rf .lake/build && lake build > /tmp/build.log 2>&1
```

Start here, and come back here before acting on anything the other tools
suggest. A module with large slack is not worth optimizing however slow it is,
and `--cut` will tell you whether a restructuring pays for itself before you do
the work.

## `edgeuse.py` — find narrow import edges

```
python3 scripts/build_time/edgeuse.py <Importer.Module> <Imported.Module>
```

Removes the import, type-checks, and reports which names the importer actually
needed from it and where each is declared.

This is the highest-value tool here. An edge that exists for a *handful* of
names, all declared earlier in the DAG, can be cut by moving those declarations
to their natural home — which can delete a long chain from the critical path.

Note the edge does not have to be *unused* to be worth attacking; it has to be
**narrow**. Conversely, a narrow edge is only worth attacking if cutting it
actually shortens the path: confirm with `dag.py --cut` first, since the
importer may reach the same chain by another route.

## `deadimports.py` — find unused import edges

```
python3 scripts/build_time/deadimports.py <Mod.Name> [...]
```

Removes each import of a module in turn and type-checks. Edges whose removal
leaves the file clean are reported.

Two cautions. Aggregator modules — the ones that exist purely to re-export a
directory — report *all* of their imports as unused; that is by design, not a
finding. And an edge that a module does not use itself may still be
load-bearing, because a module downstream of it relies on the re-export, which
per-file type-checking cannot see. Always confirm with a full `lake build`.

Expect this tool to produce hygiene rather than speed: an unused edge is
frequently implied transitively by another import, in which case removing it
leaves the critical path untouched. Check with `dag.py --cut` before assuming
otherwise.

## `profsweep.py` — find the expensive tactics inside a module

```
python3 scripts/build_time/profsweep.py <Mod.Name> [...]
```

Profiles each module and ranks it by leaf tactic time, so you can see whether a
slow module is one costly declaration or a thousand cheap ones. That distinction
decides the remedy: a *distributed* cost can be split across modules or attacked
with `../simp-opt.py`, whereas a cost concentrated in a single declaration can
only be fixed by improving that proof.

If the leaf tactic time is much smaller than the module's time in the build log,
the cost is in elaboration and kernel checking rather than in tactics, and
`../simp-opt.py` will not touch it. Profile again with a higher
`trace.profiler.threshold` to find the declaration responsible.

## `../simp-opt.py` — cheapen `simp_all` sites

```
python3 scripts/simp-opt.py <path/relative/to/lean> [...]
```

Rewrites each `simp_all` to the cheapest rung that still type-checks. `simp_all`
re-simplifies the whole local context and iterates hypotheses against each other
to a fixed point, which is far more than most sites need. See the script's
docstring for the ladder and for how it attributes failures back to sites.

Two things to know when reading its output. `grind` sits *below* both `simp`
rungs, because it is the more powerful tactic but not the cheaper one: it earns
its place only where the `simp` rungs fail outright. And the script reverts a
file whose rewrite does not make it measurably faster, so `no gain` is a normal
result meaning the sites were already at their cheapest workable form.

## Things that reliably disappoint

* **Splitting a large module.** It only pays when the module's cost is
  *distributed* and the resulting parts are genuinely independent; otherwise the
  extra module's import overhead cancels the gain.
* **Shaving a module that has slack.** It changes nothing until the module is on
  the critical path.
* **Chasing the long tail.** A large share of the critical path is per-module
  overhead — Lean startup and import loading — which even an import-only
  aggregator pays. Once the modules on the path approach that floor, the only
  remaining lever is removing modules from the chain, which costs file
  structure. Use `dag.py --set` to check whether the win you are imagining is
  worth it before spending the effort.

## Tools deliberately not kept

* `critpath.py` — a strict subset of `dag.py`; both reported the same path.
* `tryedge.sh` — subsumed by `deadimports.py`, tested one edge at a time, and
  relied on BSD-only `sed -i ''`.
* `profsum.py` — an undocumented 13-line trace summariser overlapping
  `profsweep.py`.
