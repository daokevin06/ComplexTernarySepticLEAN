import TernarySeptic.BaseLocus
import TernarySeptic.Lower
import TernarySeptic.LowerWitness
import TernarySeptic.RankValue
import TernarySeptic.Upper
import TernarySeptic.TripleBound
import TernarySeptic.Mixed

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic

theorem witness_exact : Septic witness ∧ RankLE witness 17 ∧ ¬ RankLE witness 16 :=
  ⟨witness_septic, witness_seventeen, witness_not_sixteen⟩

theorem maximum_iff_upper :
    MaximumIs17 ↔ ∀ F : Polynomial, Septic F → RankLE F 17 :=
  ⟨And.left, fun upper => ⟨upper, maximum_lower⟩⟩

/-- Every complex ternary septic is a sum of at most seventeen seventh powers. -/
theorem maximum_upper : ∀ F : Polynomial, Septic F → RankLE F 17 :=
  upper_from_wide @rankLE_triple @Mixed.bound

/-- The bound is sharp, as witnessed by x y² z⁴ + y⁶ z. -/
theorem maximum_is_17 : MaximumIs17 :=
  maximum_of_bounds maximum_upper witness_not_sixteen

/-- The set of actual complex Waring ranks of ternary septics has maximum 17. -/
theorem maximum_waring_rank : IsGreatest (Set.range waringRank) 17 :=
  greatest_of_maximum maximum_is_17

end TernarySeptic

#print axioms TernarySeptic.witness_exact
#print axioms TernarySeptic.rankLE_iff_powers
#print axioms TernarySeptic.maximum_upper
#print axioms TernarySeptic.maximum_is_17
#print axioms TernarySeptic.maximum_waring_rank
