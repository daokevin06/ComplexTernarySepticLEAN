import TernarySeptic.Rank

/-!
# A seventeen-term certificate for the witness

After removing ((y+z)^7 - (y-z)^7)/14, the fifteen directions can be
chosen on the affine cubic Y(Y² + 15Z) = 0. Five have Y = 0. The other
ten occur in pairs with opposite Y. The proof verifies the identity
directly, using only the squares of the five chosen roots.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial

private theorem eval_direction (u : Fin 3 → ℂ) (a b c : ℂ) :
    eval u (linearForm ![a, b, c]) = a * u 0 + b * u 1 + c * u 2 := by
  simp [linearForm, Fin.sum_univ_succ, add_assoc]

private def evenPart (x y z t q : ℂ) : ℂ :=
  (x + t * z) ^ 7 + 21 * q * y ^ 2 * (x + t * z) ^ 5 +
    35 * q ^ 2 * y ^ 4 * (x + t * z) ^ 3 + 7 * q ^ 3 * y ^ 6 * (x + t * z)

private theorem pair_fold (x y z c t s r : ℂ) :
    c * (x + s * y + t * z) ^ 7 + (c * (x + (-s) * y + t * z) ^ 7 + r) =
      2 * c * evenPart x y z t (s ^ 2) + r := by
  unfold evenPart
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem witness_seventeen : RankLE witness 17 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (300 : ℂ) (n := 2) (by decide)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (270 : ℂ) (n := 2) (by decide)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (15 : ℂ) (n := 2) (by decide)
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (-90 : ℂ) (n := 2) (by decide)
  obtain ⟨f, hf⟩ := IsAlgClosed.exists_pow_nat_eq (-270 : ℂ) (n := 2) (by decide)
  let c : Fin 17 → ℂ :=
    ![1/2365272000, 1/2365272000, -1/1665619200, -1/1665619200,
      1/135320850, 1/135320850, 1/990662400, 1/990662400,
      -1/17684956800, -1/17684956800,
      -1/4783086000, 1/286278300, -1/63617400, -1/65973600, 1/88792200,
      1/14, -1/14]
  let p : Fin 17 → Fin 3 → ℂ :=
    ![![1,a,-20], ![1,-a,-20], ![1,b,-18], ![1,-b,-18], ![1,d,-1], ![1,-d,-1],
      ![1,e,6], ![1,-e,6], ![1,f,18], ![1,-f,18],
      ![1,0,-20], ![1,0,-9], ![1,0,-3], ![1,0,8], ![1,0,9],
      ![0,1,1], ![0,1,-1]]
  refine ⟨c, p, ?_⟩
  rw [MvPolynomial.funext_iff]
  intro u
  simp only [witness, map_sum, map_mul, map_pow, map_add, eval_X, eval_C]
  simp [c, p, Fin.sum_univ_succ]
  simp only [eval_direction, one_mul]
  rw [pair_fold, pair_fold, pair_fold, pair_fold, pair_fold, ha, hb, hd, he, hf]
  unfold evenPart
  ring

end TernarySeptic
end
