module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialLeMax
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ExistsLogHeightMvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

private theorem oneLeElim {F κ : Type} [Field F] [Finite κ] (v : AbsoluteValue F ℝ)
    (b : κ → F) : 1 ≤ ⨆ o : Option κ, v (o.elim 1 b) := by
  simpa using Arithmetic.V.LastSumUnivCastSuccTheory.leCiSupFiniteRangeLe_3 v (fun o : Option κ => o.elim 1 b) none

private theorem aevalLeElim {F κ : Type} [Field F] [Finite κ] {L S : ℕ} (v : AbsoluteValue F ℝ)
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (b : κ → F) (c : ℝ)
    (h : ∀ j, ∀ R : ℝ, 1 ≤ R → (∀ i, v (b i) ≤ R) → v (aeval b (Q j)) ≤ c * R ^ S) :
    (⨆ j, v (aeval b (Q j))) ≤
      c * ((⨆ k : Unit, v ((fun _ : Unit => (1 : F)) k)) *
        ∏ _j : Unit, (⨆ o : Option κ, v (o.elim 1 b)) ^ S) := by
  simp only [map_one, ciSup_const, one_mul, Finset.univ_unique, Finset.prod_singleton]
  exact ciSup_le fun j => h j _ (oneLeElim v b) fun i =>
    Arithmetic.V.LastSumUnivCastSuccTheory.leCiSupFiniteRangeLe_3 v (fun o : Option κ => o.elim 1 b) (some i)

theorem logHeightBound_31 {F κ : Type} [Field F] [NumberField F] [Finite κ] {L S : ℕ}
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (hQ : ∀ j, Bounded S (Q j)) (b : κ → F) :
    logHeight (fun j => aeval b (Q j)) ≤
      S * logHeight (fun o : Option κ => o.elim 1 b) + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have honeImpl : (fun _ : Unit => (1 : F)) ≠ 0 := fun h => one_ne_zero (congrFun h ())
  have hb : ∀ _j : Unit, (fun o : Option κ => o.elim 1 b) ≠ 0 :=
    fun _ h => one_ne_zero (congrFun h none)
  have key := Arithmetic.V.LastSumUnivCastSuccTheory.heightLeMult (fun j => aeval b (Q j))
    (fun _ : Unit => (1 : F)) honeImpl (fun _ : Unit => fun o : Option κ => o.elim 1 b) hb (fun _ => S)
    (c := 2 ^ S) (one_le_pow₀ one_le_two)
    (fun v _ => aevalLeElim v Q b _ fun j _R hR finiteIndexInProof_16 => by
      simpa [mul_pow] using mvPolynomialLeSupport_2 v (hQ j) b hR finiteIndexInProof_16)
    (fun v hvImpl => (aevalLeElim (S := S) v Q b 1 fun j _R hR finiteIndexInProof_16 => by
      simpa using mvPolynomialLeMax v
        (AdmissibleAbsValues.isNonarchimedean v hvImpl) (hQ j) b hR finiteIndexInProof_16).trans_eq (one_mul _))
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have hLogHeightEqLogHeightOne : logHeight (fun _ : Unit => (1 : F)) = 0 := logHeight_one
  rw [hcard, hLogHeightEqLogHeightOne, Real.log_pow] at key
  simp only [Finset.univ_unique, Finset.sum_singleton, zero_add] at key
  linarith

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
