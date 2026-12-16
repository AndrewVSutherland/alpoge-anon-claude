module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd2
public import P.ResidueConePoints.ProfileSpans.ConeIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem distLeMul_24 {sc : UltrafilterTendstoAtTopRepData} (hω : w.subalgebraInProof sc.ω) (hc : w.algebraMapInProof ≤ sc.T) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, MeasurableCondition sc.n (a i))
    (ha : ∀ i k μ, a i k μ ≤ 1) {V V' : ν → MixedSampleSpace → 𝓞 L} {x x' : w.W.M.F}
    (hx : w.SubmoduleZModCondition sc a V x) (hx' : w.SubmoduleZModCondition sc a V' x') {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ}
    (hZImpl : Loc Z) (hZu : IsUniformLocal Z) (hH : Real.log (Fintype.card Δ) ≤ sc.G) (κ : ν → Δ → 𝓞 L) {m : ℕ}
    (hm : 0 < m) (hml : (m : ℝ) < sc.lo)
    (hV' : ∀ α, eventProbability (fun t => V' α t ≠ (m : 𝓞 L) * V α t + κ α (Z t)) ≤ sc.τ / 4)
    (hE : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n (sc.τ / 4) E V ∧ Indep (fun t i => E i t) Z) :
    dist (x' ⊞₂ entropyFiltration w.W Z) (x ⊞₂ entropyFiltration w.W Z) ≤ 50 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ : 0 < sc.τ := sc.valuePos_2
  have he : 0 < sc.e := sc.valuePos
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.polynomialIdentity P x' ⊞₂ w.polynomialIdentity P (entropyFiltration w.W Z)) (w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P (entropyFiltration w.W Z)) ≤ 2 * sc.e := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hx'.2.2 hx.2.2) (by norm_num) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.submoduleAddSubmonoid := hω hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hPropDecidable : sc.lo ≤ (P : ℝ) := (sc.existsComputableEffectiveCase P hP).1
    obtain ⟨E, ⟨squarefreeInProof_10, hEV⟩, hEZ⟩ := hE P hP
    have hMStrictBound_2 : m < (P : ℕ) := by exact_mod_cast hml.trans_le hPropDecidable
    have hcop : Nat.Coprime m ((P : ℕ) ^ sc.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
        ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hm hMStrictBound_2)))
    set u : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ sc.n))ˣ := fun _ => ZMod.unitOfCoprime m hcop with hu
    have hu' : ∀ i, ((u i : (ZMod ((P : ℕ) ^ sc.n))ˣ) : ZMod ((P : ℕ) ^ sc.n)) = (m : ZMod ((P : ℕ) ^ sc.n)) :=
      fun i => ZMod.coe_unitOfCoprime m hcop
    set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ sc.n) := fun i c => w.fractionRingAlgebraMap P sc.n (i.2 • κ i.1 c) with hκ'
    set E' : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n) :=
      fun i o => (u i : ZMod ((P : ℕ) ^ sc.n)) * E i o + κ' i (Z o) with hEImpl
    have hs₁ := Indep.mvPolynomialDvdAeval squarefreeInProof_10 hEZ fun _ => Equiv.piCongrRight fun i => Units.mulLeft (u i)
    have hs₂ := Indep.mvPolynomialDvdAeval hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
    have hInfinitePlaceIdentity : IsUniformLocal (fun o i => E' i o) := hs₂.1
    have hByIdentity_25 : ∀ α τ', eventProbability (fun o => E' (α, τ') o ≠ w.fractionRingAlgebraMap P sc.n (τ' • V' α o)) ≤ sc.τ := by
      intro α τ'
      have hb := ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.addBound_5 (hEV α τ') (hV' α) (A := fun o =>
        E' (α, τ') o ≠ w.fractionRingAlgebraMap P sc.n (τ' • V' α o)) (fun o h1 h2 => by
          simp only [not_not, ne_eq] at h1 h2 ⊢
          have hvImpl : τ' • ((m : 𝓞 L)) = (m : 𝓞 L) := by
            first
              | (rw [← nsmul_one, smul_comm, smul_one])
              | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ') m
          rw [h2, smul_add, smul_mul', map_add, w.mulIdentity_25 hSp, hvImpl, w.zModIdentity_24 hSp, ← h1]
          simp only [hEImpl, hκ', hu'])
      linarith
    have d₁ := h₁ E' ⟨hInfinitePlaceIdentity, hByIdentity_25⟩
    have d₂ := h₂ E ⟨squarefreeInProof_10, fun α τ' => (hEV α τ').trans (by linarith)⟩
    have hcone : (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E' i)) ⊞₂ entropyFiltration (w.A.res P) Z =
        (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i)) ⊞₂ entropyFiltration (w.A.res P) Z := by
      have key := coneIdentity_24 (w.sys P h7) hs (fun i μ _ => ha i 0 μ) u κ' squarefreeInProof_10 hEZ
      have keyImpl := congrArg (w.core P).evalEqZero_2 key
      erw [(w.core P).coneIdentityMatrixEq, (w.core P).coneIdentityMatrixEq, (w.core P).rangeStepEq hZImpl] at keyImpl
      simp only [Cone.lNeCard, ZeroFreeHalfPlane.spanIdentity_10] at keyImpl
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
      exact keyImpl
    rw [w.polynomialIdentityEqRes_2 hSp hZImpl]
    calc dist (w.polynomialIdentity P x' ⊞₂ entropyFiltration (w.A.res P) Z) (w.polynomialIdentity P x ⊞₂ entropyFiltration (w.A.res P) Z)
        ≤ dist (w.polynomialIdentity P x' ⊞₂ entropyFiltration (w.A.res P) Z)
            ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E' i)) ⊞₂ entropyFiltration (w.A.res P) Z) +
          dist ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E' i)) ⊞₂ entropyFiltration (w.A.res P) Z)
            (w.polynomialIdentity P x ⊞₂ entropyFiltration (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (distBound _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (distBound _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := le_trans (by norm_num) (le_trans hd1Impl w.cardLeAlgebraMap)
  have hF0 : (entropyFiltration w.W Z).firstMoment = 0 := (w.W.normIdentity (setoidKer hZImpl)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSquarefreeIdentity : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hHZ : H Z ≤ √sc.G ^ 2 := by rw [hSquarefreeIdentity]; exact (ZeroFreeHalfPlane.logBound_3 hZImpl).trans hH
  have hFa := algebraMapInProof_9 w hZImpl hsq he he1 hHZ
  rw [hSquarefreeIdentity] at hFa
  have hsG : √sc.G ≤ sc.G := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have key := w.distLeAdd_2 sc hω hc hx'.2.1 hx.2.1 hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (mul_nonneg hAlgebraMapNonneg (by linarith)) (by nlinarith [mul_le_mul_of_nonneg_left (show √sc.G + 1 ≤ 3000 * sc.G by linarith) hAlgebraMapNonneg]) hDepGtIdentity
  linarith

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
