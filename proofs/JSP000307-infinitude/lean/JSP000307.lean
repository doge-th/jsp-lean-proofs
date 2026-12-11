import Erdos372

/-!
# JSP-000307 / Erdős Problem 372

This wrapper exposes the complete infinitude theorem under the submission's
original target name. The proof is the Apache-2.0-licensed formalization by
Tristan Martin and contributors, vendored at upstream commit
`3a68a3e594f31d3bcea6d5d8136689ea82e4b925`; see `../VENDORED.md`.
-/

namespace JSP000307

/-- There are infinitely many triples of consecutive integers whose largest
prime factors are strictly decreasing. -/
theorem jsp_000307 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite :=
  Erdos372Project.erdos_372

#print axioms jsp_000307

end JSP000307
