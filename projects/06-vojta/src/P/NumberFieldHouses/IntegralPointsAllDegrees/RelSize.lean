import P.NumberFieldHouses.IntegralPointsAllDegrees.AllDegreesFormRange
import P.NumberFieldHouses.IntegralPointsAllDegrees.LamNonneg

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}

theorem FormSizeCoeffLamData.mono {Λ Λ' : ℝ} (hG : FormSizeCoeffLamData a N Λ G) (hΛ : Λ ≤ Λ') : FormSizeCoeffLamData a N Λ' G :=
  ⟨hG.nonneg.trans hΛ, hG.form, fun i m => (hG.size i m).trans hΛ, hG.lead⟩

theorem valueNonneg_26 (a : ℕ) (l : Fin 5) : 0 ≤ wt a l := by
  fin_cases l <;> simp [wt]

theorem eNNRealLeMul (ha : 1 ≤ a) (l : Fin 5) : wt a l ≤ a := by
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases l <;> simp [wt, h]

theorem NumberFieldDenMvPolynomialCofData.mono {Λ Λ' h : ℝ} {m₀ : 𝓞 F} {z : Fin 5 → 𝓞 F} (hz : NumberFieldDenMvPolynomialCofData a N Λ G h m₀ z)
    (hΛ : Λ ≤ Λ') : NumberFieldDenMvPolynomialCofData a N Λ' G h m₀ z where
  rel i := ⟨(hz.rel i).1, fun m => ((hz.rel i).2.1 m).trans hΛ, (hz.rel i).2.2⟩
  castNonnegDivNonneg := hz.castNonnegDivNonneg.trans hΛ
  size l := (hz.size l).trans (mul_le_mul_of_nonneg_left (by linarith) (valueNonneg_26 a l))
  norm := le_trans (by linarith) hz.norm
  ne := hz.ne
  off := hz.off

omit [NumberField F] in
theorem mvPolynomialEqZero_31 {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) (q : Fin 2)
    (h : MvPolynomial.eval z (matrixZMod G m₀ q) = 0) :
    MvPolynomial.eval (fun l => σ (z l)) (matrixZMod (G.map (MvPolynomial.map σ)) (σ m₀) q) = 0 := by
  have e := MvPolynomial.eval₂_comp_left σ (RingHom.id _) z (matrixZMod G m₀ q)
  rw [aevalIdentity_31, MvPolynomial.eval_map]
  simpa [h, Function.comp_def] using e.symm

theorem pMemSubmoduleSubfield {p : ℕ} [Fact p.Prime] {n k : ℕ} {ρ : Fin 2 → MvPolynomial (Fin 5) (WittVectorSubfieldCarrier p)} {u : ℕ → Fin 5}
    {g : ℕ → ℕ} {τ : Fin 5 → ℝ} {γ : ℕ → ℝ} {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 5 => n}
    (h₁ : P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k) (h₂ : P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) τ (γ 0))
    (h₃ : P ∈ (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p _ _ (MvPolynomial.X (u 0)) ^ g 0} ⊔
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k fun i => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (aevalIdentity p (fun _ : Fin 5 => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)) * submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k) :
    P ∈ submoduleSubfield_6 p n k ρ u g τ γ 1 := by
  simp only [submoduleSubfield_6, Arithmetic.null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf]
  exact ⟨⟨h₁, h₂⟩, fun _ => h₃⟩

theorem finrankFinrankPosLe (x : 𝓞 F) : normFinrank x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [normFinrank, div_le_iff₀ hd, mul_comm]
  exact normLeFinrank x

end Arithmetic.AllDegreesForm
