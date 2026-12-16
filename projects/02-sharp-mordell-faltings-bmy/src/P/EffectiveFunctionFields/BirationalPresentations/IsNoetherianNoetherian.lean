module

public import P.EffectiveFunctionFields.BirationalPresentations.BirationalData

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.modularFormCard (logDiscr)
open Fintype (card)

private theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [logDiscr] using Real.log_nonneg h

private theorem boundedDegree {σ : Type} {g g' : ℕ} {q : MvPolynomial σ ℤ} (h : Bounded g q)
    (hg : g ≤ g') : Bounded g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem boundedDegreeMemSupport {σ : Type} (q : MvPolynomial σ ℤ) :
    Bounded (q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs) q :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le⟩

private theorem transLtCastLe {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι}
    {β : φ → ι} {k k' : ℕ} (h : PrimeSubfieldCondition_8 I z β k) (hk : k ≤ k') : PrimeSubfieldCondition_8 I z β k' := by
  intro p _ hp x₀ hx₀ hβ
  obtain ⟨R, hR, hNeInProof, heq⟩ := h p (hk.trans_lt hp) x₀ hx₀ hβ
  refine ⟨R, fun f => ?_, hNeInProof, heq⟩
  have hle : submoduleDep p (fun _ : ζ => 2) (ResidueGeometry.PrimeFieldClosure p) 1 k ≤ submoduleDep p _ _ 1 k' :=
    restrictSupport_mono _ fun a (ha : _ ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
  exact hle (hR f)

theorem isNoetherianNoetherian_6 : ValuationConditionCondition_47 := by
  intro _ G hG overInProof_24 ι ζ φ _ _ _ I z β k hk d δ hδ C
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  have hsize : ∀ q ∈ S, q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs ≤
      S.sup fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs :=
    fun q hq => Finset.le_sup
      (f := fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs) hq
  set g := card ι + card ζ + card φ + k + d + ⌈C / δ⌉₊ + 1 +
    S.sup fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have hMaxEqAdd : C ≤ g * g * δ := by
    have h1 : C / δ ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C / δ⌉₊ ≤ g))
    calc C = C / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ g * δ := by gcongr
      _ ≤ g * g * δ := by gcongr; nlinarith
  have hG0Impl : (0 : ℝ) < G g := by
    exact_mod_cast (pow_pos (by omega) _).trans_le (hG.2 g)
  have hρ : (0 : ℝ) < g * δ / G g := by positivity
  refine ⟨g * δ / G g, hρ, fun F _ _ hd J t a b hD hI hh hβ hw hvImpl => ?_⟩
  have hJImpl : 0 ≤ J := (pos_of_mul_pos_right ((oneBound_5 F).trans hD |>.trans_lt' one_pos) hρ.le).le
  have hspanImpl : Ideal.span (S : Set (MvPolynomial ι ℤ)) = I := hS
  have hFinrankIdentity : ∀ l, ht (t l) ≤ g * (g * δ * J) := fun l =>
    (hh l).trans (by nlinarith [mul_le_mul_of_nonneg_right hMaxEqAdd hJImpl])
  have key := overInProof_24 ι ζ φ S z β g (by omega)
    (fun q hq => boundedDegree (boundedDegreeMemSupport q) ((hsize q hq).trans (by omega)))
    (hspanImpl ▸ transLtCastLe hk (by omega)) F (by rw [hd]; omega) (g * δ * J) t a b
    (by rw [mul_comm (G g : ℝ), ← le_div_iff₀ hG0Impl]; convert hD using 1; ring)
    (fun q hq => hI q (hspanImpl ▸ Ideal.subset_span hq)) (fun f i => hFinrankIdentity _)
    (fun f => ⟨hβ f, hFinrankIdentity _⟩) hw (fun v i => ?_)
  · rw [mul_assoc] at key
    exact lt_of_mul_lt_mul_left key (by positivity)
  · rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero, mul_zero]
      positivity
    · have := (Real.log_le_iff_le_exp hpos).2 (hvImpl v i)
      calc (G g : ℝ) * Real.log (v (t (z (a v) i))) ≤ G g * (g * δ / G g * J) := by gcongr
        _ = g * δ * J := by field_simp

end Arithmetic.CurveReduction.EffectiveFormImpl
