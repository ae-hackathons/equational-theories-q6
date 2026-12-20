# A two-equation answer to ETP §14(6)

Start with [Two-identities.md](Two-identities.md). The target is the question about [surjunctive models in the ETP paper](https://teorth.github.io/equational_theories/paper.pdf#page=65). The question asks for an equational theory, so two universally quantified identities are allowed.

With Lean 4.15.0 installed, run `sh verify.sh`. This performs a clean build with Std and checks the axiom report for `Q6.Pair.answer_two`. No Mathlib or search output is needed.

## What a reviewer should compare

- **Language.** In `Two.lean`, expand `A'`, `B'`, `T` and `F` in `Laws2`. Both fields are equations using a single binary operation. All three variables are universally quantified in each equation.
- **Finite models.** The first conjunct of `answer_two` quantifies over every operation on every carrier in the given universe. A list covering the carrier expresses finiteness. All its elements must be equal. The theorem thus rules out every nontrivial finite model.
- **Infinite witness.** The next two clauses use the same operation `op2` on `M` and show that no finite list covers it. The older operation in `Surjunctive.lean` is not the witness used in this theorem.
- **Definability.** Inspect `Term.val`, `Formula.holds` and `Definable`. Point parameters are allowed. The formula characterizes the entire graph of the function on the same model. The final clause proves both implications for all these unary self-maps.

The extension to subsets of finite powers in the exposition is outside this Lean theorem. No single-law result, external referee endorsement or priority claim is made.
