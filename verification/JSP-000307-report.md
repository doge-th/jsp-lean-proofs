# JSP-000307 Lean verification report

## Conclusion

**Overall verdict: Verification passed.**

The pinned proof revision fully formalizes the clarified JSP-000307 / Erdős
Problem #372 infinitude statement. The target is not a finite witness and has no
conditional prime-family hypothesis. Its build, direct source checks, official
target audit and kernel replay all passed, and its transitive axiom dependencies
are only `propext`, `Classical.choice` and `Quot.sound`.

| Required question | Judgment | Decisive evidence |
| --- | --- | --- |
| Does the proof address the specified original problem? | **Yes** | `JSP000307.jsp_000307` is `Set.Infinite` of the exact `Nat.maxPrimeFac` strictly-decreasing predicate used by formal-conjectures for Erdős #372. |
| Did the specified commit actually pass verification? | **Yes** | Proof commit `f8397059b36eab96e7af81d9449f9938f1ca0669`; official `audit.py run` returned `standard_axioms_only`, all five commands exited 0, and `inputs_stable` is `true`. |
| Does it fully solve the original problem? | **Yes** | The completed proof establishes infinitude directly through `Erdos372Project.erdos_372`; no finite-existence substitution or extra premise remains. |
| Does it meet the Lean completeness requirements for this verification? | **Meets** | Clean target checks, standard axioms only, and successful `leanchecker` replay of the wrapper, all nine project proof modules and the largest-prime-factor dependency module. |

This is a machine-checked formalization verdict, not a human expert review of
the underlying research argument, an originality determination, or an award
decision. Attribution and eligibility remain matters for the maintainers.

## Pinned evidence and provenance

- Proof repository: <https://github.com/doge-th/jsp-lean-proofs>
- Branch: `fix/jsp-000307-infinitude`
- **Verified proof commit:**
  `f8397059b36eab96e7af81d9449f9938f1ca0669`
- Project root: `proofs/JSP000307-infinitude/lean`
- Target source: `JSP000307.lean`
- Target declaration: `JSP000307.jsp_000307`
- Target source SHA-256:
  `8a16f76e687f51e0cfbf002c9e67aebc7a0d22f4cbdda2adb4a56e241b81f480`
- Dependency manifest SHA-256:
  `7e5883a6100e574da4586e00762f3e72da4040e1cf2437ab09ec2061281dee2e`
- Verification date: 2026-12-11.

This report and its raw evidence are added in the immediately following commit
on the same branch. That documentation commit does not modify any proof source;
the commit pinned in the submission remains the verified commit above.

### Upstream attribution

The complete underlying proof is **Tristan Martin's** Apache-2.0 formalization,
not original work by TanHao:

- Upstream: <https://github.com/tristan-mrtn/erdos-372>
- Upstream commit:
  `3a68a3e594f31d3bcea6d5d8136689ea82e4b925`
- Local provenance: `proofs/JSP000307-infinitude/VENDORED.md`
- Retained license: `proofs/JSP000307-infinitude/LICENSE`

TanHao's contribution is limited to the source snapshot, submission-name
wrapper, build-target registration, removal of deliberately broken audit-only
negative controls, documentation and verification. The upstream proof files
are unchanged. The previous report's assertion that the finite `n = 13`
witness fully solved the clarified infinitude problem is withdrawn.

## Statement correspondence

The submitted declaration is:

```lean
theorem JSP000307.jsp_000307 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite :=
  Erdos372Project.erdos_372
```

The vendored project also proves:

```lean
theorem Erdos372Project.erdos_372_official :
    type_of% Erdos372.erdos_372
```

against `google-deepmind/formal-conjectures` commit
`599cfdfc8758de33186b134b3da34563305b7e9c`. Only the upstream statement's type
is used; its placeholder proof is not a dependency.

| Original requirement | Formal counterpart | Coverage |
| --- | --- | --- |
| Infinitely many qualifying starting integers | `Set.Infinite` | Full; not an existential finite witness |
| Three consecutive integers | `n`, `n + 1`, `n + 2` | Full |
| Largest prime factor | `Nat.maxPrimeFac` from the pinned formal-conjectures definition | Full |
| Strict decrease in the required order | Two chained `>` inequalities | Full, both directions and equalities excluded |
| Catalog domain `n ≥ 2` | The set's `n = 0` and `n = 1` junk cases fail the predicate (`0 > 1` and `1 > 2` are false) | Removing these finitely many exceptions from an infinite set leaves infinitely many valid witnesses |
| No additional mathematical assumptions | The target has no parameters or hypotheses | Full |

The old root theorem is now named `jsp_000307_finite_witness`, so it cannot be
mistaken for this infinitude target.

## Environment and execution

- Host: macOS `darwin 27.2.0`, arm64.
- Lean: `4.33.1` (`leanprover/lean4:v4.33.1`).
- Lake: `5.0.0-src+819816b`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Formal-conjectures: `599cfdfc8758de33186b134b3da34563305b7e9c`.
- Transitive dependencies: pinned in `lean/lake-manifest.json`.
- Cache: 8,689 compiled Mathlib files reused through the standard
  `lake exe cache get` mechanism; project modules were built locally.
- Working-tree check: official preflight and post-run checks both found the
  exact pinned HEAD and an empty Git status. This was a clean prepared working
  tree with trusted dependency caches, not a claim of a fresh network-free
  clone or a security sandbox.

Commands run from `proofs/JSP000307-infinitude/lean` unless noted:

| Check | Actual result |
| --- | --- |
| `lake exe cache get` | Exit 0; 8,689 cached files decompressed successfully |
| `lake build` | Exit 0; full proof built, then final configuration completed **9,001 jobs**, including `JSP000307` |
| `lake env lean JSP000307.lean` | Exit 0; target axioms `[propext, Classical.choice, Quot.sound]` |
| `lake env lean Verify.lean` | Exit 0; all 45 listed finished theorems have only the three standard axioms |
| `bash ../scripts/check_axioms.sh` | Exit 0; `OK: standard axioms only.` |
| `lake env leanchecker JSP000307` | Exit 0 |
| `bash ../scripts/replay_kernel.sh` | Exit 0; all nine `Erdos372.*` modules and `FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac` replayed successfully |
| Official `audit.py preflight` | Exit 0; `ready_for_target_checks: true`, no issues |
| Official `audit.py run` | Exit 0; target `standard_axioms_only`, all five commands exit 0, `inputs_stable: true` |

The official audit used the competition repository's
`skills/lean-verify/scripts/audit.py` and a one-target manifest covering the
infinitude requirement. It ran `lake build +JSP000307`, direct elaboration of
`JSP000307.lean`, and an independently generated `Audit0000.lean` bridge with
`#check`, `#print` and `#print axioms`. Exact command arguments, working
directories, durations, exit codes and log hashes are in
`JSP-000307-audit-f839705/result.json`.

## Source-integrity and trust checks

Retained proof sources were scanned for `sorry`, `admit`, `axiom`,
`native_decide`, `debug.skipKernelTC`, `implemented_by` and `extern`. The only
keyword matches in retained proof files are explanatory comments; there are no
such proof commands or declarations. The optional upstream negative controls,
which deliberately contained false theorems and disabled-kernel examples, were
removed from the submission snapshot and are explicitly documented in
`VENDORED.md`.

The target has:

- no `sorryAx` or placeholder proof;
- no `native_decide` or compiler/runtime computation axiom;
- no added unproved axiom or extra hypothesis;
- no non-standard transitive axiom;
- no retained kernel-bypass fixture.

Verification levels actually completed: static statement/source review, actual
Lean build and source checks, official target-scoped audit, transitive axiom
audit, and external `leanchecker` kernel replay. No separate human mathematical
review or independent comparator-based research review is claimed.

## Reproducible artifacts

All paths below are under `verification/JSP-000307-audit-f839705/`:

- `manifest.json` — original-problem and target manifest used for the official audit;
- `preflight-result.json` — pinned revision and preflight result;
- `result.json` — complete official target-audit result;
- `Audit0000.lean` — generated target correspondence and axiom-audit bridge;
- `0000-0.log`, `0000-1.log`, `0000-2.log` — official build, source and bridge logs;
- `version-0.log`, `version-1.log` — Lake and Lean versions;
- `lake-build-and-axioms.log` — full build, wrapper output and 45-theorem audit;
- `kernel-replay.log` — wrapper build, standard-axiom check and all kernel-replay results.

The report is a submitter self-check. It does not infer originality, priority,
identity, eligibility, payment, or merge approval.
