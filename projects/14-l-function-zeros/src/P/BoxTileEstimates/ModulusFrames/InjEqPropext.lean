module
public import P.BoxTileEstimates.ModulusFrames.SpanUniv
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound4
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.PowLeMatrix
public import P.GaloisReductionEstimates.UniformModularVariables.RecGt
public import P.GaloisReductionEstimates.CoordinateRenamings.SubmoduleMatrixGt2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.AddLeftCancelDivLtDivOfLtOfDvdTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

theorem mulEqCoprime {σ : Type} [DecidableEq σ] {m : ℕ} {Q : Fin m → Nat.Primes}
    (hQ : Function.Injective Q) (A : Fin m → Finset σ) {j : Fin m} {α : σ} (hα : α ∈ A j) :
    (Q j : ℕ) * (univFilter_6 Q A α / Q j) = univFilter_6 Q A α ∧
      Nat.Coprime (Q j) (univFilter_6 Q A α / Q j) := by
  classical
  have hj : j ∈ Finset.univ.filter (fun i => α ∈ A i) := by simp [hα]
  have hsplit : univFilter_6 Q A α = (Q j : ℕ) * ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    unfold univFilter_6
    exact (Finset.mul_prod_erase _ (fun i => (Q i : ℕ)) hj).symm
  have hpos : 0 < (Q j : ℕ) := (Q j).2.pos
  have hdivImpl : univFilter_6 Q A α / Q j = ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    rw [hsplit, Nat.mul_div_cancel_left _ hpos]
  refine ⟨by rw [hdivImpl, ← hsplit], ?_⟩
  rw [hdivImpl]
  refine Nat.Coprime.prod_right fun i hi => ?_
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  exact (Nat.coprime_primes (Q j).2 (Q i).2).2 fun h => hij (hQ (Subtype.ext h.symm))

def zMod_216 (q n P D Ω : ℕ) [NeZero q] [NeZero n] (mvPowerSeriesPderiv : 0 < Ω) (hq : Ω ∣ q) :
    ZMod q × ZMod n → (ZMod P × Fin (q / Ω)) × (Fin Ω × ZMod D) := fun p =>
  (((((p.1.val + p.2.val : ℕ)) : ZMod P), ⟨p.1.val / Ω, Nat.div_lt_div_of_lt_of_dvd hq (ZMod.val_lt p.1)⟩),
    (⟨p.1.val % Ω, Nat.mod_lt _ mvPowerSeriesPderiv⟩, ((p.1.val + p.2.val : ℕ) : ZMod D)))

theorem injectiveZMod_9 (q n P D Ω : ℕ) [NeZero q] [NeZero n] (mvPowerSeriesPderiv : 0 < Ω) (hq : Ω ∣ q)
    (hdInProof : P * D = n) (hcop : Nat.Coprime P D) : Function.Injective (zMod_216 q n P D Ω mvPowerSeriesPderiv hq) := by
  rintro ⟨x, e⟩ ⟨x', e'⟩ h
  simp only [zMod_216, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hx : x.val = x'.val := by rw [← Nat.div_add_mod x.val Ω, ← Nat.div_add_mod x'.val Ω, h2, h3]
  have hxx : x = x' := ZMod.val_injective q hx
  subst hxx
  rw [ZMod.natCast_eq_natCast_iff] at h1 h4
  have hm : x.val + e.val ≡ x.val + e'.val [MOD n] := by
    have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h4⟩
    rwa [hdInProof] at this
  have he : e.val ≡ e'.val [MOD n] := Nat.ModEq.add_left_cancel' _ hm
  have heImpl : e.val = e'.val := by
    unfold Nat.ModEq at he
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt e), Nat.mod_eq_of_lt (ZMod.val_lt e')] at he
  exact Prod.ext rfl (ZMod.val_injective n heImpl)

theorem bijectiveZMod_4 (q n P D Ω : ℕ) [NeZero q] [NeZero n] [NeZero P] [NeZero D] (mvPowerSeriesPderiv : 0 < Ω)
    (hq : Ω ∣ q) (hdInProof : P * D = n) (hcop : Nat.Coprime P D) : Function.Bijective (zMod_216 q n P D Ω mvPowerSeriesPderiv hq) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨injectiveZMod_9 q n P D Ω mvPowerSeriesPderiv hq hdInProof hcop, ?_⟩
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  obtain ⟨r, rfl⟩ := hq
  rw [Nat.mul_div_cancel_left _ mvPowerSeriesPderiv, ← hdInProof]
  ring

theorem indepGt_19 {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {U : ∀ k, MixedSampleSpace → Γ k}
    {R : ∀ k, MixedSampleSpace → Δ k} (hW : MutuallyIndependent fun k => pairVariables (U k) (R k)) (hU : MutuallyIndependent U) (hR : MutuallyIndependent R)
    (h : ∀ k, Indep (U k) (R k)) : Indep (fun ω k => U k ω) (fun ω k => R k ω) := by
  refine ⟨locGt_2 hU.1, locGt_2 hR.1, fun c z => ?_⟩
  have e1 : (fun ω => (fun k => U k ω) = c ∧ (fun k => R k ω) = z) =
      fun ω => ∀ k, pairVariables (U k) (R k) ω = (c k, z k) := by
    funext ω; apply propext; simp only [funext_iff, pairVariables, Prod.mk.injEq, forall_and]
  have e2 : (fun ω => (fun k => U k ω) = c) = fun ω => ∀ k, U k ω = c k := by
    funext ω; exact propext funext_iff
  have e3Impl : (fun ω => (fun k => R k ω) = z) = fun ω => ∀ k, R k ω = z k := by
    funext ω; exact propext funext_iff
  rw [e1, e2, e3Impl, hW.2 (fun k => (c k, z k)), hU.2 c, hR.2 z, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have e4 : (fun ω => pairVariables (U k) (R k) ω = (c k, z k)) = fun ω => U k ω = c k ∧ R k ω = z k := by
    funext ω; exact propext Prod.ext_iff
  rw [e4]
  exact (h k).2.2 (c k) (z k)

theorem indepIffMonoGt {κ : Type} [Fintype κ] [DecidableEq κ] {q n q' : κ → ℕ} [∀ k, NeZero (q k)]
    [∀ k, NeZero (n k)] [∀ k, NeZero (q' k)] {X₁ : ∀ k, MixedSampleSpace → ZMod (q k)} {E : ∀ k, MixedSampleSpace → ZMod (n k)}
    {X' : ∀ k, MixedSampleSpace → ZMod (q' k)} (hU : IsUniformLocal fun ω k => (X₁ k ω, E k ω, X' k ω)) :
    MutuallyIndependent (fun k => pairVariables (X₁ k) (pairVariables (E k) (X' k))) ∧ (∀ k, IsUniformLocal (pairVariables (X₁ k) (pairVariables (E k) (X' k)))) ∧
      ∀ k, IsUniformLocal (pairVariables (X₁ k) (E k)) := by
  have h := (iffCardSubmoduleIndep (E := fun k => pairVariables (X₁ k) (pairVariables (E k) (X' k)))).1 hU
  refine ⟨h.2, h.1, fun k => ?_⟩
  obtain ⟨h1, h2, h3⟩ := indepIff.1 (h.1 k)
  obtain ⟨h4, -, -⟩ := indepIff.1 h2
  exact indepIff.2 ⟨h1, h4, h3.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq] at e; exact e.1⟩

theorem indepGtZMod {q n : ℕ} [NeZero q] [NeZero n] {x : MixedSampleSpace → ZMod q} {e : MixedSampleSpace → ZMod n}
    (hxe : IsUniformLocal (pairVariables x e)) (P D Ω : ℕ) [NeZero P] [NeZero D] (mvPowerSeriesPderiv : 0 < Ω) (hq : Ω ∣ q) (hdInProof : P * D = n)
    (hcop : Nat.Coprime P D) :
    Indep (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D)) ∧
      IsDeterminedBy (pairVariables x e) (pairVariables (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D))) := by
  have hb := bijectiveZMod_4 q n P D Ω mvPowerSeriesPderiv hq hdInProof hcop
  have hI := indepGt_17 hxe (Equiv.ofBijective _ hb)
  refine ⟨hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_), fun ω ω' h => ?_⟩
  · simp only [Equiv.ofBijective_apply, zMod_216, pairVariables, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    exact h
  · simp only [Equiv.ofBijective_apply, zMod_216, pairVariables, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    exact h.2
  · apply injectiveZMod_9 q n P D Ω mvPowerSeriesPderiv hq hdInProof hcop
    simp only [pairVariables, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    simp only [zMod_216, Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨⟨h1, h2⟩, h3, ?_⟩
    rw [ZMod.natCast_eq_natCast_iff']
    exact h4

theorem spanIdentity_63 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦)
    {κ : Type} [Fintype κ] (p : κ → Prop) [DecidablePred p] {u : κ → X} (hu : ∀ k, p k → u k ∈ 𝒦) :
    boxSum (Finset.univ.filter p) u = boxSum Finset.univ fun k => if p k then u k else 0 := by
  refine SmulBoxMatrixInfixlData.spanIdentity_28 h (fun i hi => hu i (Finset.mem_filter.1 hi).2) (fun i _ => ?_) fun z _ => ?_
  · split_ifs with hp
    · exact hu i hp
    · exact h.zero
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [matrixEqZero]

theorem matrixBound_216 {A : ArithmeticGaussianGeometry} (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    (hZImpl : Indep Z Z') {x : A.M.F} (hx : IsFixedByStabilizer Z' x) (hx0 : x.firstMoment = 0) {y : A.M.F} (hy : y.firstMoment = 0) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval x) + c * conePairing y (entropyFiltration A.toGaussianGeometry Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (x ⊞₂ c • entropyFiltration A.toGaussianGeometry Z)) := by
  by_cases hc : c = 0
  · subst hc
    simp [boxEqTop]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((PartitionPath.F (Setoid.ker Z)).dilate (c : ℝ)).IsFinitelySupportedFiltration := (setoidKer hZImpl.1).imp fun _ h => h.evalIff hc'
    have hF : A.F ((PartitionPath.F (Setoid.ker Z)).dilate (c : ℝ)) = c • entropyFiltration A.toGaussianGeometry Z :=
      A.toGaussianGeometry.scale c _ hc (setoidKer hZImpl.1)
    have hu : IsFixedByStabilizer Z (A.F ((PartitionPath.F (Setoid.ker Z)).dilate (c : ℝ))) := by
      rw [hF]; exact (submoduleMatrixIsClosed Z).1.smul c _ (submoduleMatrix_3 hZImpl.1)
    have h := matrixBound_13 hI ℓ hZImpl hp hu hx hx0 hy
    rwa [hF, matrixIdentity_2] at h

theorem spanIdentity_101 {K : Type} [Field K] (W : GaussianGeometry K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {V : ∀ k, MixedSampleSpace → Γ k} (hV : MutuallyIndependent V) (hL : ∀ k, Loc (V k)) (c : ℝ≥0) :
    boxSum Finset.univ (fun k => c • entropyFiltration W (V k)) = c • entropyFiltration W (fun ω k => V k ω) := by
  rw [← yIdentity W hV hL, ZeroFreeHalfPlane.normLeBoundedContinuousFunction, ZeroFreeHalfPlane.spanIdentity_3]
  simp only [Pi.one_apply, one_smul]

theorem mulLePow_78 {T β e z S t M : ℝ} (hT : 100 ≤ T) (hS : 100 ≤ S) (hCoeffMemS : z ≤ S) (hST : S ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ 6 ≤ 1) (hβ : 0 ≤ β) (ht : t ≤ 2 * z * β) (hM : 0 ≤ M) :
    t * (M * (100 * e * T)) ≤ M * β / (2 * S ^ 2) := by
  have hS0 : 0 < S := by linarith
  have hA : 0 ≤ M * (100 * e * T) := by positivity
  have h1 : t * (M * (100 * e * T)) ≤ (2 * S * β) * (M * (100 * e * T)) :=
    mul_le_mul_of_nonneg_right (ht.trans (by nlinarith)) hA
  have frameInProof_2 : S ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hS0.le hST 3
  have hT2Impl : 400 ≤ T ^ 2 := by nlinarith
  have h2 : 400 * S ^ 3 * e * T ≤ 1 := by
    have h3 : 400 * S ^ 3 * T ≤ T ^ 6 := by
      have : 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := by
        have hT0Impl : 0 ≤ T := by linarith
        have : 400 * S ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul hT2Impl frameInProof_2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right this hT0Impl
      calc 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := this
        _ = T ^ 6 := by ring
    calc 400 * S ^ 3 * e * T = e * (400 * S ^ 3 * T) := by ring
      _ ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := he
  rw [le_div_iff₀ (by positivity)]
  calc t * (M * (100 * e * T)) * (2 * S ^ 2) ≤ (2 * S * β) * (M * (100 * e * T)) * (2 * S ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (400 * S ^ 3 * e * T) * (M * β) := by ring
    _ ≤ 1 * (M * β) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = M * β := one_mul _

end ArtinLSeries.AddLeftCancelDivLtDivOfLtOfDvdTheory
