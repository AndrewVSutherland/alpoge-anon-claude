module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.ResidueBoxFamilies.CoefficientNets.DistLeMul
public import P.ResidueBoxFamilies.CoefficientNets.IcoPiSplitAt
public import P.ResidueBoxFamilies.CoefficientNets.ReduceDIteSim
public import P.ResidueBoxFamilies.CoefficientNets.DifferentialEqAevalAeval
public import P.ResidueBoxFamilies.CoefficientNets.RangeBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.CardPiFinsetOneLtPowTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem actInProof_32 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ eigenvaluesInProof_2 : FamImpl w Γ}
    {y pointSubmodule_2 : FamImpl w Δ} {δ : ℝ} (h : Le act eigenvaluesInProof_2 pointSubmodule_2 δ) (h₁ : CondSuccCondition ξ eigenvaluesInProof_2 0) (h₂ : CondSuccCondition y pointSubmodule_2 0) : Le act ξ y δ := by
  have h₁' : CondSuccCondition eigenvaluesInProof_2 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : CondSuccCondition pointSubmodule_2 y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := actInProof_2 (actInProof_3 h h₁') h₂'
  simpa using this

theorem aevalIffGt_6 {Δ : Type} [Fintype Δ] :
    CondSuccCondition (aevalIff : FamImpl w Δ) (famInProof_11 1 fun _ : Δ => ()) 0 := by
  intro X _
  have e : (aevalIff : FamImpl w Δ).Y X = 0 := rfl
  rw [e, famInProof_13, one_smul]
  have e' : entropyFiltration w.A.toGaussianGeometry (fun o => (fun _ : Δ => ()) (X o)) = 0 := valueEqZero_20 ()
  rw [e', dist_self]

theorem actInProof_22 {Γ Δ Θ carrierInProof Ω : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Θ] [DecidableEq Ω]
    {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → carrierInProof)
    (V : Γ → Δ → Ω) (c : carrierInProof → Θ) (L : Ω → Θ) (hφ : ∀ a d, φ (act a d) = φ a + c (ψ d) - L (V a d))
    (dimInProof_29 : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t) {τ h : ℝ} (isSymmInProof_32 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ dimInProof_29).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) :
    Le act (famInProof_11 (w := w) 1 φ) (famInProof_11 1 ψ) (2 * toFunToLex τ h) := by
  refine ⟨hact, fun A X modInProof => ?_⟩
  simp only [famInProof_13, one_smul]
  exact NatCastCardFilterExpectEqSumDivTheory.distLeMul_37 hact φ ψ V (fun e u x => x + c e - L u)
    (fun e u x y hxy => by simpa using hxy) hφ dimInProof_29 t ht isSymmInProof_32 hτ hh A X modInProof

theorem bijectiveGtMatrixSubmodule {κ m k N submoduleInProof_18 : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (matrixInProof_962 : Finset (matrixInProof_2 κ k → ℤ))
    (γ : CoeffEvalCondition matrixInProof_962 submoduleInProof_18) : Function.Bijective fun x : CoeffEvalCondition 𝓔 N => matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18 x γ := by
  constructor
  · intro x y hxy
    simp only [matrixSubmodule_5, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (funext fun α => add_right_cancel (congrFun hxy.2 α))
  · intro x
    refine ⟨(x.1, fun α => x.2 α - (matrixInProof_206 k (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ) α : ZMod N)), ?_⟩
    simp only [matrixSubmodule_5, sub_add_cancel]

end ArtinLSeries.CoefficientNets.CardPiFinsetOneLtPowTheory

namespace ArtinLSeries.CoefficientNets

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory

theorem matrixSubmoduleSubmodule_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {κ m k N submoduleInProof_18 : ℕ} [NeZero N] [NeZero submoduleInProof_18]
    {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {matrixInProof_962 : Finset (matrixInProof_2 κ k → ℤ)} {B : ℝ} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (injRingHom : k < m)
    (hinj : Function.Injective (matrixInProof_47 𝓔 N)) (injectiveMatrix_36 : Function.Injective (matrixInProof_47 matrixInProof_962 submoduleInProof_18))
    (hB : ∀ x α, |(matrixInProof_47 matrixInProof_962 submoduleInProof_18 x α : ℝ)| ≤ B) (hBN : B * sc.T ^ 4 ≤ N)
    (hN : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ)) (hκ : ((κ : ℝ) * (m + 1)) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : SpecAlgebraicClosureCarrier) :
    Le (matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))
      (FamilyOperations.distDistBound (artinLSeries_26 m k v) id (famInProof (w := w) k v (matrixInProof_47 matrixInProof_962 submoduleInProof_18))) (ResidueFamilyEstimates.oneInProof sc 7) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
  have h10Impl : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have hPowEqOneLtPow : (1 : ℝ) < sc.T ^ 4 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) (h10Impl.trans hT.1)) (by norm_num)
  set B' : ℝ := max B 0 with hLogHeight_13
  have hMulNonneg_3 : 0 ≤ B' := le_max_right _ _
  have hPowEqBy_333 : B' * sc.T ^ 4 ≤ N := by
    rcases le_total B 0 with hb | hb
    · rw [hLogHeight_13, max_eq_right hb, zero_mul]
      exact inlInr.le
    · rw [hLogHeight_13, max_eq_left hb]
      exact hBN
  have hLeTransIdentity_120 : B' ≤ N := le_trans (le_mul_of_one_le_right hMulNonneg_3 hcoordEach_2) hPowEqBy_333
  have hNatDegreeIdentity_8 : B < N := by
    rcases le_or_gt B 0 with hb | hb
    · linarith
    · calc B = B * 1 := (mul_one B).symm
        _ < B * sc.T ^ 4 := mul_lt_mul_of_pos_left hPowEqOneLtPow hb
        _ ≤ N := hBN
  have htargetInProof : ∀ γ α, |(matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ α : ℝ)| ≤ B' := fun γ α => (hB γ α).trans (le_max_left _ _)
  have isSymmInProof_32 : 0 ≤ (κ : ℝ) * (m + 1) * B' / N := by positivity
  have ht : ∀ x γ, PiSplitAtSymmApplyToNatAddToNatNegTheory_2.depInProof_6 𝓔 N matrixInProof_962 submoduleInProof_18 x γ ∈
      Fintype.piFinset fun _ : matrixInProof_2 κ m => ({-1, 0, 1} : Finset ℤ) :=
    fun x γ => PiSplitAtSymmApplyToNatAddToNatNegTheory_2.coeffMemA hB hNatDegreeIdentity_8 x γ
  have hh : Real.log (Fintype.piFinset fun _ : matrixInProof_2 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have hτ := PiSplitAtSymmApplyToNatAddToNatNegTheory_2.univLeCard_17 (𝓔 := 𝓔) (matrixInProof_962 := matrixInProof_962) htargetInProof hMulNonneg_3 hLeTransIdentity_120
  have hact : ∀ γ, Function.Bijective fun x => matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18 x γ := fun γ =>
    CardPiFinsetOneLtPowTheory.bijectiveGtMatrixSubmodule 𝓔 matrixInProof_962 γ
  have hsum := RpowAddOneRpowIntCastTheory_2.rangeBound_37 hT inlInr hMulNonneg_3 hPowEqBy_333 hκ
  have htermImpl : ∀ (v : SpecAlgebraicClosureCarrier) (i : ℕ) {carrierInProof : Type} (ψ : CoeffEvalCondition matrixInProof_962 submoduleInProof_18 → carrierInProof)
      (c : carrierInProof → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ)),
      (∀ γ, artinLSeriesFilter_3 v i (matrixInProof_206 (m := m) k (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ)) = c (ψ γ)) →
      Le (matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18) (famInProof_11 (w := w) 1 fun a => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N a)) (famInProof_11 1 ψ)
        (2 * toFunToLex ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro v i carrierInProof ψ c hc
    refine CardPiFinsetOneLtPowTheory.actInProof_22 hact (fun a => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N a)) ψ (PiSplitAtSymmApplyToNatAddToNatNegTheory_2.depInProof_6 𝓔 N matrixInProof_962 submoduleInProof_18) c
      (fun u => artinLSeriesFilter_3 v i ((N : ℤ) • u)) (fun a d => ?_) 0 _ ht isSymmInProof_32 hτ hh
    beta_reduce
    rw [PiSplitAtSymmApplyToNatAddToNatNegTheory_2.submoduleIdentity_171, ValRevRangeMonoTheory.subIdentity_96, ValRevRangeMonoTheory.addIdentity_275, hc]
  cases v with
  | none =>
    refine actInProof (CardPiFinsetOneLtPowTheory.actInProof_32 (actMemRange hact m
      (δ := fun _ => 2 * toFunToLex ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (famInProof_16 m none _) (famInProof_30 injRingHom.le _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i + k < m
    · rw [if_pos hik]
      have h0 := htermImpl none i (fun _ => ()) (fun _ => 0)
        (fun γ => ValRevRangeMonoTheory.zeroApplyReduceDIte hik _)
      exact CardPiFinsetOneLtPowTheory.actInProof_32 h0 (fun X _ => by simp) CardPiFinsetOneLtPowTheory.aevalIffGt_6
    · rw [if_neg hik]
      refine htermImpl none i (fun γ => artinLSeriesFilter_3 none (i + k - m) (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ))
        (fun e => if hx : ∃ γ, artinLSeriesFilter_3 none (i + k - m) (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ) = e then
          artinLSeriesFilter_3 none i (matrixInProof_206 (m := m) k (matrixInProof_47 matrixInProof_962 submoduleInProof_18 hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', artinLSeriesFilter_3 none (i + k - m) (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ') = artinLSeriesFilter_3 none (i + k - m) (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ) :=
        ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact ValRevRangeMonoTheory.reduceDIteSim (by omega) injRingHom.le hx.choose_spec.symm
  | some s =>
    refine actInProof (CardPiFinsetOneLtPowTheory.actInProof_32 (actMemRange hact m
      (δ := fun _ => 2 * toFunToLex ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (famInProof_16 m (some s) _) (subGeFam injRingHom.le s _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i < k
    · rw [if_pos hik]
      refine htermImpl (some s) i (fun γ => artinLSeriesFilter_3 (some s) i (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ))
        (fun e => if hx : ∃ γ, artinLSeriesFilter_3 (some s) i (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ) = e then
          artinLSeriesFilter_3 (some s) i (matrixInProof_206 (m := m) k (matrixInProof_47 matrixInProof_962 submoduleInProof_18 hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', artinLSeriesFilter_3 (some s) i (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ') = artinLSeriesFilter_3 (some s) i (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ) := ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact ValRevRangeMonoTheory.leTransLtSuccOfLe s hik.le injRingHom.le hx.choose_spec.symm
    · rw [if_neg hik]
      exact htermImpl (some s) i id (fun γ => artinLSeriesFilter_3 (some s) i (matrixInProof_206 (m := m) k (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ)))
        (fun _ => rfl)

end ArtinLSeries.CoefficientNets
