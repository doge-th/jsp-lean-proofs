# Vendored JSP-000307 infinitude proof

This directory contains a source snapshot of **Tristan Martin's** public
[`tristan-mrtn/erdos-372`](https://github.com/tristan-mrtn/erdos-372) project.

- Upstream commit: [`3a68a3e594f31d3bcea6d5d8136689ea82e4b925`](https://github.com/tristan-mrtn/erdos-372/commit/3a68a3e594f31d3bcea6d5d8136689ea82e4b925)
- License: Apache License 2.0; the upstream `LICENSE` is retained here.
- Original formalization author: **Tristan Martin** (`@tristan-mrtn`), with the
  AI contributions documented in the upstream `README.md`.
- Mathematical result: Erdős Problem 372, solved by Antal Balog (2001). The
  vendored formalization proves the full infinitude statement, not merely a
  finite witness or a conditional prime family.

## Local additions

The following submission-specific changes were made; the upstream Lean proof
files are unchanged:

- `lean/JSP000307.lean`: added to expose `Erdos372Project.erdos_372` under the
  target name `JSP000307.jsp_000307` and print its axiom dependencies.
- `lean/lakefile.toml`: marked with a local-change comment and extended to build
  the wrapper as a default target.
- The optional `lean/audit/` negative controls and `scripts/audit*.sh` files are
  omitted because they deliberately contain false theorems, `sorry`,
  `native_decide`, and disabled-kernel examples. They are audit fixtures, not
  part of the proof, and remain available at the pinned upstream commit. The
  upstream `AUDIT.md` is retained for its report and limitations.

The snapshot is a standalone Lake project so its Lean 4.33.1 and pinned
Mathlib/formal-conjectures dependencies do not change the versions used by the
other proof modules in the parent repository.

## Verification

From this directory:

```bash
cd lean
lake exe cache get
lake build
lake env lean JSP000307.lean
bash ../scripts/check_axioms.sh
```

The main target is:

```lean
JSP000307.jsp_000307 :
  {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
    Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite
```

This is exactly the statement of `Erdos372.erdos_372` in
`google-deepmind/formal-conjectures`. The wrapper delegates to the vendored
proof; no proof from that upstream statement's `sorry` placeholder is used.
