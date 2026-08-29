# Build-time analysis tools

The Lean build is **critical-path bound**: total work is roughly 625s spread over
183 modules, but the longest chain through the import DAG is ~139s, and the wall
time tracks that chain almost exactly. Throwing cores at it does nothing. The
only things that help are shortening the chain and making the modules on it
cheaper.

These four tools exist to find where to do that. All are read-only except
`../simp-opt.py`, and all take paths relative to `lean/`.

## `dag.py` — where the time actually goes

```
python3 scripts/build_time/dag.py <build.log> [--path] [--slack N] [--mod M] [--what-if ...]
```

Reads per-module times from a `lake build` log and the import graph from the
working tree, then reports the time-weighted critical path, each module's slack,
and — with `--what-if` — the effect of a change without building it.

Produce the log with a **clean** build, since an incremental one reports no times
for cached modules:

```
cd lean && rm -rf .lake/build && lake build > /tmp/build.log 2>&1
```

Start here. A module with large slack is not worth optimizing however slow it is.

## `edgeuse.py` — find narrow import edges

```
python3 scripts/build_time/edgeuse.py <Importer.Module> <Imported.Module>
```

Removes the import, type-checks, and reports which names the importer actually
needed from it and where each is declared.

This is the highest-value tool here. Both large wins so far came from it: an edge
that exists for a *handful* of names, all declared earlier in the DAG, can be
cut by moving those declarations to their natural home — which deletes a chain
that may be worth tens of seconds. One edge was serialising 39s of chain to reach
a single lemma.

Note the edge does not have to be *unused* to be worth attacking; it has to be
**narrow**.

## `deadimports.py` — find unused import edges

```
python3 scripts/build_time/deadimports.py <Mod.Name> [...]
```

Removes each import of a module in turn and type-checks. Edges whose removal
leaves the file clean are reported.

Always confirm with a full `lake build`: a downstream module may be relying on
the import being re-exported, which per-file type-checking cannot see.

## `profsweep.py` — find the expensive tactics inside a module

```
python3 scripts/build_time/profsweep.py <Mod.Name> [...]
```

Profiles each module and ranks it by leaf tactic time, so you can see whether a
slow module is one costly declaration or a thousand cheap ones. That distinction
decides the remedy: a *distributed* cost can be split across modules or attacked
with `../simp-opt.py`, whereas a cost concentrated in a single declaration can
only be fixed by improving that proof.

## Tools deliberately not kept

* `critpath.py` — a strict subset of `dag.py`; both reported the same path.
* `tryedge.sh` — subsumed by `deadimports.py`, tested one edge at a time, and
  relied on BSD-only `sed -i ''`.
* `profsum.py` — an undocumented 13-line trace summariser overlapping
  `profsweep.py`.

## What has already been tried

Recorded so it is not repeated:

* **`simp_all` is the dominant cost** in this development. It re-simplifies the
  whole local context, and in a proof carrying strong-induction hypotheses a
  single constructor-mismatch refutation cost over 500ms. Replacing it per site
  with the cheapest form that works took three modules from 84s/29s/21s to
  5s/12s/5s. `../simp-opt.py` automates exactly this.
* **Splitting a large module rarely helps by itself.** It only pays when the
  module's cost is *distributed* and the resulting parts are genuinely
  independent; otherwise the extra module's ~1.7s of import overhead cancels the
  gain. One three-way split measured as a wash.
* **Roughly half the remaining critical path is per-module overhead** — about
  1.65s each, even for an import-only aggregator. An empty module costs ~1.4s.
  Below about 130s the only remaining lever is deleting modules from the chain,
  which costs structure.
