#!/usr/bin/env python3
"""Diff *rule names* between the generated document and the hand-written reference.

The generated `lean/documents/bc.typ` and the hand-written `doc/` sources legitimately
differ in layout and prose, so whole-file text comparison is useless. What must agree
is the *set of named rules*: every `#nrule(name: [Foo-Bar], ...)` in one document should
have a counterpart in the other.

Four sections are compared independently:

  * the generated `= Borrow Calculus (BC)` section against `doc/BC/*.typ`;
  * the generated `= Low-Level Borrow Calculus (LLBC)` section against `doc/Proofs/llbc.typ`;
  * the generated `= LLBC^alpha` section against `doc/Proofs/llbca.typ`.
  * the generated `= Pointer Language (PL)` section against `doc/Proofs/pl.typ`.

Names listed in `scripts/check-doc-allow.txt` are exempt; that file records, with a
justification, every rule that legitimately lives on only one side. It should only ever
shrink.

Exit status is 1 when an unexplained difference is found.
"""

from __future__ import annotations

import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GENERATED = os.path.join(ROOT, "lean", "documents", "bc.typ")
ALLOW = os.path.join(ROOT, "scripts", "check-doc-allow.txt")

BC_HEADING = "\n= Borrow Calculus (BC)"
LLBC_HEADING = "\n= Low-Level Borrow Calculus (LLBC)"
LLBCA_HEADING = "\n= LLBC#super"
PL_HEADING = "\n= Pointer Language (PL)"


def strip_noise(src: str) -> str:
    """Remove Typst block comments, line comments and non-authoritative blocks.

    `#info[...]`, `#todo[...]` and `#warning[...]` bodies are historical or aspirational
    and are explicitly not authoritative, so rules mentioned inside them do not count.
    """
    src = re.sub(r"/\*.*?\*/", "", src, flags=re.S)
    src = re.sub(r"^[ \t]*//.*$", "", src, flags=re.M)
    for macro in ("info", "todo", "warning", "question"):
        src = drop_bracketed(src, "#" + macro + "[")
    return src


def drop_bracketed(src: str, opener: str) -> str:
    """Delete every `opener ... ]` block, honouring nesting."""
    out = []
    i = 0
    while True:
        j = src.find(opener, i)
        if j < 0:
            out.append(src[i:])
            return "".join(out)
        out.append(src[i:j])
        k = j + len(opener)
        depth = 1
        while k < len(src) and depth:
            if src[k] == "[":
                depth += 1
            elif src[k] == "]":
                depth -= 1
            k += 1
        i = k


def rule_names(src: str) -> set[str]:
    """Every `#nrule(name: [...])` label in `src`."""
    src = strip_noise(src)
    names = set()
    for match in re.finditer(r"#nrule\(", src):
        start = match.end() - 1
        depth = 0
        end = start
        while end < len(src):
            if src[end] == "(":
                depth += 1
            elif src[end] == ")":
                depth -= 1
                if depth == 0:
                    break
            end += 1
        label = re.search(r"name:\s*\[([^\]]*)\]", src[match.start():end + 1])
        if label:
            names.add(label.group(1).strip())
    return names


def read(path: str) -> str:
    with open(path, encoding="utf-8") as handle:
        return handle.read()


def allow_list() -> set[str]:
    if not os.path.exists(ALLOW):
        return set()
    names = set()
    for line in read(ALLOW).splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            names.add(line)
    return names


def generated_sections() -> tuple[str, str, str, str]:
    src = read(GENERATED)
    bc_at = src.index(BC_HEADING)
    llbc_at = src.index(LLBC_HEADING)
    llbca_at = src.index(LLBCA_HEADING)
    pl_at = src.index(PL_HEADING)
    return (src[bc_at:llbc_at], src[llbc_at:llbca_at],
            src[llbca_at:pl_at], src[pl_at:])


def reference_bc() -> str:
    parts = []
    for path in sorted(glob.glob(os.path.join(ROOT, "doc", "BC", "*.typ"))):
        if os.path.basename(path).startswith("00-"):
            # `00-examples.typ` is worked examples, not the rule set.
            continue
        parts.append(read(path))
    return "\n".join(parts)


def report(section: str, generated: set[str], reference: set[str],
           allowed: set[str]) -> int:
    only_generated = sorted(generated - reference - allowed)
    only_reference = sorted(reference - generated - allowed)
    if not only_generated and not only_reference:
        print(f"  {section}: OK "
              f"({len(generated)} generated, {len(reference)} reference)")
        return 0
    print(f"  {section}: MISMATCH")
    for name in only_generated:
        print(f"    generated only (missing from doc/): {name}")
    for name in only_reference:
        print(f"    reference only (not registered for doc generation): {name}")
    return 1


def main() -> int:
    allowed = allow_list()
    bc_generated, llbc_generated, llbca_generated, pl_generated = generated_sections()
    print("check-doc: rule-name diff, lean/documents/bc.typ vs doc/")
    status = report("BC", rule_names(bc_generated), rule_names(reference_bc()),
                    allowed)
    status |= report(
        "LLBC", rule_names(llbc_generated),
        rule_names(read(os.path.join(ROOT, "doc", "Proofs", "llbc.typ"))),
        allowed)
    status |= report(
        "LLBCa", rule_names(llbca_generated),
        rule_names(read(os.path.join(ROOT, "doc", "Proofs", "llbca.typ"))),
        allowed)
    status |= report(
        "PL", rule_names(pl_generated),
        rule_names(read(os.path.join(ROOT, "doc", "Proofs", "pl.typ"))),
        set())
    if status:
        print("check-doc: FAILED. Either register the rule for document generation, "
              "add it to the reference, or record it in scripts/check-doc-allow.txt "
              "with a justification.")
    return status


if __name__ == "__main__":
    sys.exit(main())
