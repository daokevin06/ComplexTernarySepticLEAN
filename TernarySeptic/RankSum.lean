import TernarySeptic.Rank

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic

theorem rankLE_add {F G : Polynomial} {s t : ℕ}
    (hF : RankLE F s) (hG : RankLE G t) : RankLE (F + G) (s + t) := by
  obtain ⟨c, p, hc⟩ := hF
  obtain ⟨d, q, hd⟩ := hG
  refine ⟨Fin.append c d, Fin.append p q, ?_⟩
  rw [hc, hd, Fin.sum_univ_add]
  simp

theorem rankLE_mono {F : Polynomial} {s t : ℕ} (h : RankLE F s)
    (hle : s ≤ t) : RankLE F t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa only [add_zero] using rankLE_add h (rankLE_zero k)

theorem rankLE_term (c : ℂ) (p : Fin 3 → ℂ) :
    RankLE (MvPolynomial.C c * linearForm p ^ 7) 1 := by
  refine ⟨fun _ => c, fun _ => p, ?_⟩
  simp

theorem rankLE_restore {F : Polynomial} {s : ℕ} {c : ℂ} {p : Fin 3 → ℂ}
    (h : RankLE (F - MvPolynomial.C c * linearForm p ^ 7) s) :
    RankLE F (s + 1) := by
  simpa only [sub_add_cancel] using rankLE_add h (rankLE_term c p)

end TernarySeptic
