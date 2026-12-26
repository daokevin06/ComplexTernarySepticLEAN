import TernarySeptic.Tangent
import TernarySeptic.SimpleQuintic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic.Double
open MvPolynomial

private theorem transverse_at {G Q : Polynomial} {p : Fin 3 → ℂ}
    (hs : ∃ i, eval p (pderiv i Q) ≠ 0)
    (ht : ∀ v : Fin 3 → ℂ, (∀ A : Polynomial, Apolar G 5 A → tangentEval p v A = 0) →
      ∃ c : ℂ, v = c • p) :
    ∃ A, Apolar G 5 A ∧ ∃ i j,
      eval p (pderiv i Q * pderiv j A - pderiv j Q * pderiv i A) ≠ 0 := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,k,hj,hk,hjk⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  by_contra! h
  let u (l m : Fin 3) := (if m = l then eval p (pderiv i Q) else 0) -
    (if m = i then eval p (pderiv l Q) else 0)
  have hr (l : Fin 3) : ∃ c : ℂ, u l = c • p := by
    apply ht
    intro A hA
    change (∑ m, u l m * eval p (pderiv m A)) = 0
    simpa [u, sub_mul, Finset.sum_sub_distrib, ite_mul] using h A hA i l
  obtain ⟨c,hc⟩ := hr j
  obtain ⟨d,hd⟩ := hr k
  have he : eval p (pderiv i Q) = c * p j := by simpa [u,hj] using congrFun hc j
  have hne : c ≠ 0 := by
    intro hc0
    exact hi (he.trans (by rw [hc0, zero_mul]))
  have hz : 0 = c * p k := by simpa [u, hk, Ne.symm hjk] using congrFun hc k
  have hpk := (mul_eq_zero.mp hz.symm).resolve_left hne
  have he' : eval p (pderiv i Q) = d * p k := by simpa [u,hk] using congrFun hd k
  exact hi (he'.trans (by rw [hpk, mul_zero]))

/-- After the chord correction, the remaining cubic can be moved without
changing its gradient at p. The only possible quintic base is simple. -/
theorem interior_chord {G L R : Polynomial} {p : Fin 3 → ℂ}
    (hG : Septic G) (_hL : L.IsHomogeneous 1) (hp : Prime L) (he : eval p L = 0)
    (hR : Apolar G 3 R) (hn : ¬ L ∣ R) (hs : ∃ i, eval p (pderiv i R) ≠ 0)
    (h3 : ∀ N : Polynomial, N.IsHomogeneous 1 → eval p N = 0 → Apolar G 3 (L^2 * N))
    (hb : ∀ y : Fin 3 → ℂ, y ≠ 0 → IsBasePoint (pairing G) 2 5 y →
      ∃ c : ℂ, c ≠ 0 ∧ y = c • p)
    (ht : ∀ v : Fin 3 → ℂ, (∀ A : Polynomial, Apolar G 5 A → tangentEval p v A = 0) →
      ∃ c : ℂ, v = c • p) : RankLE G 15 := by
  obtain ⟨N,hN,hpn,hnN⟩ := exists_line_not_dvd hp p
  have hnn : N ≠ 0 := fun e => hnN (e.symm ▸ dvd_zero L)
  have hu := squarefree_of_linear hN hnn
  have hi (c : ℂ) : R ≠ C c * (L^2*N) := by
    intro e
    apply hn
    rw [e, sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right L L) N) _
  obtain ⟨i, hw⟩ := exists_wronskian (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hnn) hi
  have hw' : R * pderiv i (L^2*N) - L^2*N * pderiv i R ≠ 0 :=
    fun e => hw (sub_eq_zero.mpr (sub_eq_zero.mp e).symm)
  have hcommon (D : Polynomial) (h1 : D*D ∣ R) (h2 : D*D ∣ L^2*N) : IsUnit D := by
    have hc : IsRelPrime (L^2) R := (hp.irreducible.isRelPrime_iff_not_dvd.mpr hn).pow_left
    have hd : IsRelPrime (D*D) (L^2) := by
      intro d hx hy
      exact hc hy (hx.trans h1)
    exact hu _ (hd.dvd_of_dvd_mul_left h2)
  obtain ⟨t,ht'⟩ := (pencil_squarefree hw' hcommon).exists_notMem
  let Q := R + C t * (L^2 * N)
  have hq : Apolar G 3 Q := hR.pencil (h3 N hN hpn) t
  have hsq : Squarefree Q := Classical.byContradiction (fun e => ht' e)
  have hqs : ∃ j, eval p (pderiv j Q) ≠ 0 := by
    obtain ⟨j,hj⟩ := hs
    refine ⟨j, ?_⟩
    unfold Q
    rw [map_add, pderiv_C_mul, pderiv_mul]
    simpa [he, hpn] using hj
  obtain ⟨A,ha,k,j,hkj⟩ := transverse_at hqs ht
  apply rankLE_of_simple_quintic_base hG hq hsq
  intro y hy _ hbase
  obtain ⟨c,hc,rfl⟩ := hb y hy hbase
  refine ⟨A,ha,k,j,?_⟩
  have hd := ((homogeneous_pderiv (by decide : 1 ≤ 3) hq.1 k).mul
    (homogeneous_pderiv (by decide : 1 ≤ 5) ha.1 j)).sub
    ((homogeneous_pderiv (by decide : 1 ≤ 3) hq.1 j).mul
      (homogeneous_pderiv (by decide : 1 ≤ 5) ha.1 k))
  rw [eval_smul_of_homogeneous hd]
  exact mul_ne_zero (pow_ne_zero _ hc) hkj

end TernarySeptic.Double
end
