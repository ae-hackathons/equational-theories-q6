# Can infinity act finite?

![A smiling infinity symbol waves to a tiny blue dot on graph paper.](cover.png)

In a full theater, ask everyone to move one seat to the right. In a finite row, someone runs out of seats. In an infinite row numbered 1, 2, 3, … everyone gets a seat and seat 1 stays empty.

**Can two equations allow an infinite system where no such shuffle can be defined, yet rule out every finite system with more than one element?** Yes. This gives a Lean-checked answer to [Question 6 in the Equational Theories Project paper](https://teorth.github.io/equational_theories/paper.pdf#page=65).

[Read the two-equation proof](Two-identities.md) · [Inspect the Lean theorem](Two.lean) · [Hackathon project](https://www.agencyhackathon.com/h/math-hackathon/p/cmxtlidy3007lmo326241ewvj)

## Which shuffles count?

As [Terence Tao clarified](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Writing.20the.20paper.html#:~:text=the%20intention%20is%20to%20restrict), the question concerns definable maps. Imagine each seat is also the name of its original occupant. A shuffle assigns each occupant a destination using a first-order formula built from the system’s single binary operation, equality and any finitely many named points.

In our infinite model, **everyone gets a distinct seat if and only if every seat gets filled**. The key is that every such rule agrees outside finitely many points with either a constant or a permutation. A finite change to a permutation cannot leave a seat empty without sending two people to the same seat.

## Verify the result

With Lean 4.15.0 and its standard library, run

```sh
sh verify.sh
```

The script builds in a temporary directory and checks the [axiom report](verified.txt). The theorem `Q6.Pair.answer_two` proves that every nonempty finite model is a singleton, constructs an infinite model satisfying the same two identities, and proves both directions of the shuffle property for all first-order definable self-maps with parameters. See the [review guide](REVIEW.md) for the definitions.

The [written proof](Two-identities.md) also treats definable subsets of finite Cartesian powers. That extension is outside the Lean theorem. Whether one identity suffices remains open here. We make no priority claim.

For comparison, [the earlier construction](Three-identities.md) uses a different model. Run `sh check-lean.sh` to check the two-, three- and four-identity versions and compare with [the recorded output](axioms.txt).
