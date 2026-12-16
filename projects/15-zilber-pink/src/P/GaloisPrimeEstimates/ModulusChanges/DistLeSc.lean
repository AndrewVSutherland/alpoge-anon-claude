module
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.ModModOfDvd
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeMul
public import P.GaloisPrimeEstimates.ModulusChanges.RealHcone
public import P.GaloisPrimeEstimates.ModulusChanges.PropDecidableHcomm
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ModulusChanges.ZModGtSubmodule
public import P.GaloisPrimeEstimates.ModulusChanges.AdjoinMembershipIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.ScGtLeRfl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem measurableCondition_3 (n : ℕ) : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem scCondition {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε ε' : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : ν → MixedSampleSpace → 𝓞 L} (h : w.ScCondition P n ε E V)
    (hε : ε ≤ ε') : w.ScCondition P n ε' E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans hε⟩

theorem powBoundInProof_830 {sc : UltrafilterTendstoAtTopRepData} {P : Nat.Primes} (hP : P ∈ sc.ω.S) {q : ℕ} [NeZero q] {d : ℕ} (hd : 1 ≤ d)
    (h : 10 * (d : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) :
    (d : ℝ) * ((P : ℕ) ^ sc.n : ℕ) / q ≤ sc.τ / 4 ∧ (P : ℕ) ^ sc.n ≤ q := by
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hpowImpl : ((P : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPY _
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hτ := sc.valuePos_2
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.hPowBound_2
    have he := sc.addLeLog
    have hT := sc.tEqLeSelfPowLe
    have he0 := sc.valuePos
    have hEBound : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg he0.le (by linarith)) hEBound
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hY0Impl : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := pow_nonneg hP0 _
  push_cast
  constructor
  · rw [div_le_iff₀ hq]
    nlinarith
  · have : ((P : ℝ)) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this

theorem submoduleGt_60 {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    w.SubmoduleZModCondition sc (mulSemiringActionInProof β fun _ : Unit => a) (fun _ => w.submoduleInProof_5 1 X) (J.Y X) := by
  classical
  have he : sc.e ≤ 1 / 10 := by
    have h1 := sc.addLeLog
    have hT := sc.tEqLeSelfPowLe
    have : 1 / sc.T ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ⟨PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eNNRealLeBall w J.toNeZeroSubmoduleZModDigitsData hX, J.approx X hX, ?_⟩
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (J.names X hX) he fun P _ hP E hE => ?_
  have hu : IsUniformLocal (E ((), β)) :=
    @evalAddMonoidHomZMod _ _ (@instDecidableEqProd _ _ (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b))) _ _ _ hE.1 ((), β)
  have hE1 : w.DigitsCondition P sc.n sc.τ (E ((), β)) (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) := by
    refine ⟨hu, ?_⟩
    have h2 := hE.2 () β
    have e : ∀ o, β • w.submoduleInProof_5 1 X o = lieLeNorm (w.linearIndependentMemSubmodule β) (X o) := fun o => (w.toExtOneSmulEq β X o).symm
    simpa only [e] using h2
  have mkRep := w.derivationEqSpan β P sc.n (b := fun _ : Unit => a) (fun _ => J.of_applyInProof) E hE.1
  change dist _ (w.derivationInProof.lNeCard P sc.n _ E) ≤ _
  rw [mkRep]
  rw [Finset.univ_unique]
  simp only [boxSum, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, boxEqTop]
  exact hP _ hE1


theorem scGtSubmodule (sc sc' : UltrafilterTendstoAtTopRepData) (hScIdentity_4 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hτ' : sc'.τ ≤ sc.τ)
    (hTT : sc.T ≤ sc'.T) (hc : w.algebraMapInProof ≤ sc.T) (heImpl : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (cardInProof_134 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G)
    (differentiableOnEqExp : Real.log (sc.G / sc.e) ≤ sc'.T) {M : ℕ} [NeZero M] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.MulSemiringActionCarrier sc M a) {Y : MixedSampleSpace → expIdentity w.D M} (hY : IsUniformLocal Y) :
    w.SubmoduleZModCondition sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) (fun _ => w.submoduleInProof_5 1 Y) (w.pderivIdentity J Y) := by
  classical
  have hd1Impl : 1 ≤ Fintype.card w.D := by rw [w.cardEqFinrank]; exact Module.finrank_pos
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.finrankPos
  have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
    rw [Finset.card_univ, w.cardEqFinrank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have hTBound_2 := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he0 := sc.valuePos
  have hValueNonneg_2 : ∀ τ₀ : L ≃ₐ[ℚ] L, ∃ ζ : w.NeZeroSubmoduleZModDigitsData sc'.ω τ₀ M sc'.n (a τ₀) sc.G sc.G sc.e sc'.τ sc.e,
      ζ.Y = (J τ₀).Y := fun τ₀ => by
    rw [hScIdentity_4, hn']
    exact PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w (J τ₀).toNeZeroSubmoduleZModDigitsData le_rfl le_rfl le_rfl hτ' le_rfl
  choose ζ hζ using hValueNonneg_2
  have hptImpl : w.pderivIdentity J Y = boxSum Finset.univ fun τ₀ => (ζ τ₀).Y Y := by
    simp only [PairMemDomUpperData.pderivIdentity, hζ]
  rw [hptImpl]
  have hN' : (Fintype.card w.D : ℝ) ≤ Real.exp sc'.T := by
    have := Real.add_one_le_exp sc'.T
    linarith
  have hG : 50 * w.algebraMapInProof * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G ≤ sc'.G := by
    have hN2 : ((Fintype.card w.D : ℕ) : ℝ) ^ 2 ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have hA0Impl : 0 ≤ 50 * w.algebraMapInProof := by linarith
    have hScEqMulNonneg : 0 ≤ sc'.T * sc.G := mul_nonneg (by linarith) (by linarith)
    calc 50 * w.algebraMapInProof * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G
        = (50 * w.algebraMapInProof * ((Fintype.card w.D : ℕ) : ℝ) ^ 2) * (sc'.T * sc.G) := by ring
      _ ≤ (50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2) * (sc'.T * sc.G) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 hA0Impl) hScEqMulNonneg
      _ = 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G := by ring
      _ ≤ sc'.G := hG'
  have hinImpl : w.subalgebraInProof sc'.ω := by rw [hScIdentity_4]; exact (J 1).subalgebraInProof_10
  have hst : ∀ α : Unit × (L ≃ₐ[ℚ] L), MeasurableCondition sc'.n (a α.2) := fun α => by
    rw [hn']; exact (J α.2).of_applyInProof
  have ha0 : ∀ α : Unit × (L ≃ₐ[ℚ] L), (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ((), i) ≠ α) →
      a α.2 = 0 := fun α h => absurd rfl (h α.2 (Finset.mem_univ _))
  exact PairMemDomUpperData.spanGt w (sc := sc') (ν := Unit) (ι := L ≃ₐ[ℚ] L) Finset.univ
    (N := Fintype.card w.D) hcard hd1Impl (fun τ₀ => ((), τ₀)) (fun i _ j _ h => congrArg Prod.snd h)
    (fun i => a i.2) ha0 hst (q := fun _ => M) (G₀ := sc.G) (e₀ := sc.e) (ε₀ := sc.e) ζ hinImpl he0.le
    (fun _ => Y) (fun _ _ => hY) (fun _ => w.submoduleInProof_5 1 Y) (fun _ _ => rfl) he0 cardInProof_134 heImpl (by linarith) differentiableOnEqExp hN' hG

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem PairMemDomUpperData.distLeMul_44 (sc : UltrafilterTendstoAtTopRepData) (hc : w.algebraMapInProof ≤ sc.T) (hlo : 1 < sc.lo)
    {β : L ≃ₐ[ℚ] L} {b : ℕ → ℝ → ℝ≥0} {adjoinMembership v' q : ℕ} [NeZero adjoinMembership] [NeZero v'] [NeZero q] (hq : q = adjoinMembership * v')
    (JB : w.AtTopMeasureCondition sc β q b) (adjoinMembership_35 : w.AtTopMeasureCondition sc β adjoinMembership b) (X : MixedSampleSpace → expIdentity w.D q) (hX : IsUniformLocal X) :
    dist (JB.Y X ⊞₂ entropyFiltration w.W (fun o => zMod_18 adjoinMembership v' (X o)))
      (adjoinMembership_35.Y (fun o => zModQ adjoinMembership (X o)) ⊞₂ entropyFiltration w.W (fun o => zMod_18 adjoinMembership v' (X o))) ≤ 50 * sc.e := by
  classical
  have hq1Impl : adjoinMembership = 1 * adjoinMembership * 1 := by ring
  obtain ⟨hlowImpl, htop, hind⟩ :=
    indepIff.1 (adjoinMembershipGt (m0 := 1) (M := adjoinMembership) (v₁ := 1) hq1Impl hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.cardEqFinrank]; exact Module.finrank_pos
  have hx := ScHYTheory.submoduleGt_60 w adjoinMembership_35 hlowImpl
  have hx' := ScHYTheory.submoduleGt_60 w JB hX
  refine w.distLeMul_24 JB.subalgebraInProof_10 hc (ν := Unit) (a := mulSemiringActionInProof β fun _ => b) ?_ ?_ hx hx' htop.1 htop ?_
    (fun _ c => (adjoinMembership : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) c) (m := 1) one_pos (by exact_mod_cast hlo) ?_ ?_
  · intro i
    unfold mulSemiringActionInProof
    split_ifs
    · exact JB.of_applyInProof
    · exact ScHYTheory.measurableCondition_3 _
  · intro i k μ
    unfold mulSemiringActionInProof
    split_ifs
    · exact JB.le_one k μ
    · simp
  · rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hqA : (1 : ℝ) ≤ adjoinMembership := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne adjoinMembership)
    have hv0Impl : (0 : ℝ) < v' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v')
    have hvImpl : (v' : ℝ) ≤ q := by
      rw [hq]; push_cast; nlinarith
    have hl := Real.log_le_log hv0Impl hvImpl
    have hlq := JB.hCardBound
    have hIndepGt := sc.maxBound
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    push_cast at this ⊢
    linarith
  · intro _
    have h0 : ∀ t, ¬ (w.submoduleInProof_5 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.submoduleInProof_5 1 (fun o => zModQ adjoinMembership (X o)) t +
        (adjoinMembership : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (zMod_18 adjoinMembership v' (X t))) := fun t => by
      simp only [ne_eq, not_not, Nat.cast_one, one_mul]
      exact ScHYTheory.adjoinMembershipIdentity hq (w.linearIndependentMemSubmodule 1) (X t)
    have hτ := sc.valuePos_2
    have hp : eventProbability (fun t => w.submoduleInProof_5 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.submoduleInProof_5 1 (fun o => zModQ adjoinMembership (X o)) t +
        (adjoinMembership : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (zMod_18 adjoinMembership v' (X t))) = 0 := by
      simp only [eventProbability, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    obtain ⟨hr, realInProof_31⟩ := ScHYTheory.powBoundInProof_830 hP (q := adjoinMembership) hd adjoinMembership_35.hat
    obtain ⟨E, hE, hI⟩ := ScHYTheory.zModGtSubmodule w (JB.subalgebraInProof_10 hP) sc.n realInProof_31 hlowImpl htop.1 hind
    exact ⟨E, ScHYTheory.scCondition w hE hr, hI⟩

theorem PairMemDomUpperData.scGtLeRfl_2 (sc sc₁ sc' : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.algebraMapInProof ≤ sc.T) (hTT : sc.T ≤ sc'.T) (hScIdentity_4 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hScIdentity_5 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (heImpl : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (cardInProof_134 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (differentiableOnEqExp : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (finiteTypeEqSpec : TowerConstantsImpl g Lp) (iA tA : ℕ) (hIABound : iA ≤ tA) (htA : tA ≤ g.K) {adjoinMembership : ℕ} [NeZero adjoinMembership]
    (prodMulDistribHprod : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * adjoinMembership)
    (adjoinMembership_3 : w.AtTopMeasureCondition sc₁ 1 adjoinMembership (g.icoIndicator iA tA)) (adjoinMembership_35 : w.AtTopMeasureCondition sc σ adjoinMembership (finiteTypeEqSpec.rangeCardBound iA))
    (Y : MixedSampleSpace → expIdentity w.D adjoinMembership) (hYLePow : IsUniformLocal Y) :
    w.SubmoduleZModCondition sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) i.2).of_applyInProof)
      (fun _ => w.submoduleInProof_5 1 Y) (adjoinMembership_3.Y Y ⊞₂ adjoinMembership_35.Y Y) := by
  exact ScHYTheory.scGtLeRfl w sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc hTT hScIdentity_4 hn' hScIdentity_5 hY' hτ' heImpl cardInProof_134
    hG' differentiableOnEqExp σ finiteTypeEqSpec iA tA hIABound htA prodMulDistribHprod adjoinMembership_3 adjoinMembership_35 Y hYLePow

theorem PairMemDomUpperData.distLeSc (sc sc₁ sc' : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) (hc : w.algebraMapInProof ≤ sc.T) (hTT : sc.T ≤ sc'.T) (hScIdentity_4 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n)
    (hScIdentity_5 : sc'.lo = sc.lo)
    (hY' : sc'.Y = sc.Y) (hτ' : sc'.τ ≤ sc.τ) (heImpl : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (cardInProof_134 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (differentiableOnEqExp : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (finiteTypeEqSpec : TowerConstantsImpl g Lp) (iA tA : ℕ) (hIABound : iA ≤ tA) (htA : tA ≤ g.K)
    {m0 M v₁ v' adjoinMembership q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero adjoinMembership] [NeZero q]
    (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') (hm0 : (m0 : ℝ) ≤ w.algebraMapInProof) (hclo : w.algebraMapInProof < sc.lo)
    (prodMulDistribHprod : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * M)
    (adjoinMembership_3 : w.AtTopMeasureCondition sc₁ 1 adjoinMembership (g.icoIndicator iA tA)) (adjoinMembership_35 : w.AtTopMeasureCondition sc σ adjoinMembership (finiteTypeEqSpec.rangeCardBound iA))
    (J : w.MulSemiringActionCarrier sc M (fun τ' => (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) τ').of_applyInProof))
    (X : MixedSampleSpace → expIdentity w.D q) (hX : IsUniformLocal X) :
    dist ((adjoinMembership_3.Y (fun o => zModQ adjoinMembership (X o)) ⊞₂ adjoinMembership_35.Y (fun o => zModQ adjoinMembership (X o))) ⊞₂
        entropyFiltration w.W (fun o => zModExpIdentity_2 m0 M v₁ adjoinMembership (X o)))
      (w.pderivIdentity J (fun o => expIdentity_13 m0 M (X o)) ⊞₂ entropyFiltration w.W (fun o => zModExpIdentity_2 m0 M v₁ adjoinMembership (X o))) ≤ 50 * sc'.e := by
  classical
  obtain ⟨hmid, hCutEqMin, hind⟩ := indepIff.1 (expIdentityGt_4 hA hq hX)
  obtain ⟨hlowImpl, -, -⟩ := indepIff.1 (adjoinMembershipGt hA hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.cardEqFinrank]; exact Module.finrank_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hMaxEqDivLtOne : (1 : ℝ) ≤ m0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m0)
  have hMulNonnegIdentity_12 : (1 : ℝ) ≤ v₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne v₁)
  have hScIdentity_8 := sc'.valuePos_2
  have hMq : (M : ℝ) ≤ adjoinMembership := by
    have h1 : (1 : ℝ) ≤ m0 * v₁ := one_le_mul_of_one_le_of_one_le hMaxEqDivLtOne hMulNonnegIdentity_12
    rw [hA]; push_cast; nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M)]
  have hCardIdentity_26 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * adjoinMembership :=
    prodMulDistribHprod.trans (mul_le_mul_of_nonneg_left hMq hScIdentity_8.le)
  have hx := ScHYTheory.scGtSubmodule w sc sc' hScIdentity_4 hn' hτ' hTT hc heImpl cardInProof_134 hG' differentiableOnEqExp J hmid
  have hx' := w.scGtLeRfl_2 sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc hTT hScIdentity_4 hn' hScIdentity_5 hY' hτ' heImpl cardInProof_134 hG' differentiableOnEqExp
    σ finiteTypeEqSpec iA tA hIABound htA hCardIdentity_26 adjoinMembership_3 adjoinMembership_35 (fun o => zModQ adjoinMembership (X o)) hlowImpl
  have hSubalgebraEqAdjoinMembership : w.subalgebraInProof sc'.ω := by rw [hScIdentity_4, ← hω]; exact adjoinMembership_3.subalgebraInProof_10
  have hcTImpl : w.algebraMapInProof ≤ sc'.T := hc.trans hTT
  refine w.distLeMul_24 hSubalgebraEqAdjoinMembership hcTImpl (ν := Unit)
    (a := fun i => (leRfl_2 σ (g.leRfl iA tA) (finiteTypeEqSpec.cardBoundLeRfl iA) i.2).of_applyInProof) ?_
    (fun i k μ => (J i.2).le_one k μ) hx hx' hCutEqMin.1 hCutEqMin ?_ (fun _ c => subalgebraEnd_5 (w.linearIndependentMemSubmodule 1) m0 M c) (m := m0)
    (Nat.pos_of_ne_zero (NeZero.ne m0)) (by rw [hScIdentity_5]; linarith) ?_ ?_
  · intro i
    rw [hn']
    exact (J i.2).of_applyInProof
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hvm : (v₁ : ℝ) * m0 ≤ adjoinMembership := by
      rw [hA]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ v₁ * m0)]
    have hl : Real.log v₁ + Real.log m0 ≤ Real.log adjoinMembership := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hvm
    have hlq := adjoinMembership_3.hCardBound
    rw [hT] at hlq
    have hIndepGt := sc'.maxBound
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    nlinarith
  · intro _
    have h0 : ∀ t, ¬ (w.submoduleInProof_5 1 (fun o => zModQ adjoinMembership (X o)) t ≠ (m0 : 𝓞 L) * w.submoduleInProof_5 1 (fun o => expIdentity_13 m0 M (X o)) t +
        subalgebraEnd_5 (w.linearIndependentMemSubmodule 1) m0 M (zModExpIdentity_2 m0 M v₁ adjoinMembership (X t))) := fun t => by
      simp only [ne_eq, not_not]
      exact adjoinMembershipEqExpIdentity hA hq (w.linearIndependentMemSubmodule 1) (X t)
    have hp : eventProbability (fun t => w.submoduleInProof_5 1 (fun o => zModQ adjoinMembership (X o)) t ≠ (m0 : 𝓞 L) *
        w.submoduleInProof_5 1 (fun o => expIdentity_13 m0 M (X o)) t + subalgebraEnd_5 (w.linearIndependentMemSubmodule 1) m0 M (zModExpIdentity_2 m0 M v₁ adjoinMembership (X t))) = 0 := by
      simp only [eventProbability, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    have hCardEqHY : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * M := by rw [hY', hn']; exact prodMulDistribHprod
    obtain ⟨hr, realInProof_31⟩ := ScHYTheory.powBoundInProof_830 hP (q := M) hd hCardEqHY
    obtain ⟨E, hE, hI⟩ := ScHYTheory.zModGtSubmodule w (hSubalgebraEqAdjoinMembership hP) sc'.n realInProof_31 hmid hCutEqMin.1 hind
    exact ⟨E, ScHYTheory.scCondition w hE hr, hI⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl
