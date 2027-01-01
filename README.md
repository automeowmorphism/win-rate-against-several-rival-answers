# The win rate against several rival answers

[Paper](paper.pdf) · [Lean statements](RivalChallenge.lean) · [Lean proof](Rival)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Yang Cai and Weiqiang Zheng, 2026](https://arxiv.org/abs/2601.08777), Section 5): we show a user k answers, and a rival shows ℓ answers. We win if one of ours is at least as good for the user as all of the rival's. We may choose our answers at random, but we don't know the rival's. Which win probability can we guarantee for every population of users?

**Answer:** suppose that every copy of an answer has its own independent random utility. Write k = qℓ + r with 0 ≤ r < ℓ.

- If we may choose the k answers together, the best number is q/(q+1) + r/(ℓ(q+1)(q+2)).
- If they are independent draws from one distribution, as in the policies that Cai and Zheng construct, the best number is 1 − (ℓ/(k+1)) · (1 − (1 − 1/ℓ)^(k+1)).

For k = ℓ = 2 these are 1/2 and 5/12. Cai and Zheng proved the lower bound max(0, (k+1−ℓ)/(k+1)) from a few simple properties of the preferences. If only these properties are assumed, their bound is best possible.

## Details

- **Special cases:** neither number can be raised if every user has a strict ranking, or if all users have Plackett–Luce preferences.
- **Independent rival:** if the rival's answers are independent draws too, the best number is k/(k+ℓ). For independent policies this is Theorem 6 of Cai and Zheng.
- **What it does not say:** the numbers are for the worst population. The good policy depends on the population, and we give no efficient way to find it. The result does not say how much a given language model gains from choosing its answers together.
- **Known before:** Cai and Zheng settled ℓ = 1. The case where ℓ divides k and the answers are chosen together uses an argument of [Jiang, Munagala and Wang](https://arxiv.org/abs/1910.14008) about committees. We found neither formula in earlier work, but may have missed it.
- **In Lean:** all six theorems of the paper, with nothing assumed beyond Lean's standard axioms. The lower bound of Cai and Zheng is cited from their paper, not proved in Lean. Remarks 4.2 and 7.2 are proved only on paper.
- **Written by:** GPT-6.3 Astra and Claude Opus 5.6. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`RivalChallenge.lean`](RivalChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
