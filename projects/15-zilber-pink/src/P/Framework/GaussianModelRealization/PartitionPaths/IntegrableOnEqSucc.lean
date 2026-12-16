module

public import Mathlib

@[expose] public section

open Set MeasureTheory
namespace ArithmeticProofFramework.FlatRealization.EqOfMulEqMulRightCardSubtypeTheory

theorem integrableOnEqSucc {f : ℝ → ℝ} {n : ℕ} (e : Fin (n + 1) → ℝ) (he : Monotone e)
    (c : Fin n → ℝ) (hc : ∀ α : Fin n, ∀ t ∈ Ioc (e α.castSucc) (e α.succ), f t = c α)
    (h0 : ∀ t, e (Fin.last n) < t → f t = 0) : IntegrableOn f (Ioi (e 0)) ∧
      ∫ t in Ioi (e 0), f t = ∑ α : Fin n, (e α.succ - e α.castSucc) * c α := by
  induction n with
  | zero =>
    have hf : EqOn f 0 (Ioi (e 0)) := fun t ht => h0 t ht
    exact ⟨integrableOn_zero.congr_fun hf.symm measurableSet_Ioi,
      by simp [setIntegral_congr_fun measurableSet_Ioi hf]⟩
  | succ n ih =>
    have h01Impl : e 0 ≤ (e ∘ .succ) 0 := he (Fin.zero_le _)
    have hI : EqOn f (fun _ => c 0) (Ioc (e 0) ((e ∘ .succ) 0)) := hc 0
    obtain ⟨hint, hvalImpl⟩ := ih (e ∘ .succ) (he.comp Fin.strictMono_succ.monotone) (c ∘ .succ)
      (fun α t => by simpa only [Function.comp_apply, Fin.succ_castSucc] using hc α.succ t)
      (fun t ht => h0 t (by simpa using ht))
    have hIntegrableOnConstIdentity := (integrableOn_const (μ := volume) (by simp)).congr_fun hI.symm measurableSet_Ioc
    rw [← Ioc_union_Ioi_eq_Ioi h01Impl, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hIntegrableOnConstIdentity hint, hvalImpl, setIntegral_congr_fun measurableSet_Ioc hI, setIntegral_const,
      Real.volume_real_Ioc_of_le h01Impl, Fin.sum_univ_succ]
    exact ⟨hIntegrableOnConstIdentity.union hint, by simp⟩

end ArithmeticProofFramework.FlatRealization.EqOfMulEqMulRightCardSubtypeTheory
