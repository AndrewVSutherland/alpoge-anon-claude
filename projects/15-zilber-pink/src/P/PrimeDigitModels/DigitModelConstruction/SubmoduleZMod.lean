module

public import P.PrimeDigitModels.DigitModelConstruction.SpanUnivGtAdd

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (bothInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (spanIdentity_23 emptyEqZero_2 invFunMemMapEq zModInfty)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

private theorem valueNeZero_114 (v : OnePoint (ZMod p)) : onePointZMod_9 p (e p 0) (e p 1) v ≠ 0 := by
  intro h
  induction v using OnePoint.rec <;> simpa [onePointZMod_9, e] using congrArg (fun f : FpSpace p => (f 0, f 1)) h

private theorem reflIdentity_2 (v : OnePoint (ZMod p)) : onePointZMod (linearForm p (.refl ℕ) (e p 0))
    (linearForm p (.refl ℕ) (e p 1)) v = linearForm p (.refl ℕ) (onePointZMod_9 p (e p 0) (e p 1) v) := by
  induction v using OnePoint.rec <;> funext ω <;> simp [onePointZMod, onePointZMod_9, formEqSym, mulEqMvPolynomial]

omit [W.IsDense] in
private theorem indicatorIdentityEqRefl_2 (D : PrimeDigitModel W) {a b : MixedSampleSpace → ZMod p} (h : IsUniformLocal (pairVariables a b)) :
    ∃ g : mixedRenamingGroup, ∀ γ, IsBoundedWeight p γ → ∀ v, D.weightedFiltration γ (onePointZMod a b v) =
      g • (D.B (.refl ℕ)).F γ (onePointZMod_9 p (e p 0) (e p 1) v) := by
  have h0 := DupNamespaceIsDenseTheory.finTwoArrowEquivLinearIndependent (ι := .refl ℕ) (DupNamespaceIsDenseTheory.linearIndependentZMod_3 (p := p))
  obtain ⟨g, ha, hb⟩ :=
    ExportDependsOnTheory.residualByPowEqDecayLog h0.1 h.1 (ExportDependsOnTheory.bothInProof h0 h)
  refine ⟨g, fun γ hγ v => ?_⟩
  rw [D.link _ _ _ hγ (valueNeZero_114 v),
    D.eqv γ hγ g _ (DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear (valueNeZero_114 v)), ← reflIdentity_2 v, ← ha, ← hb]
  induction v using OnePoint.rec <;> rfl

private theorem reflSuccCondition (D : PrimeDigitModel W) {u : W.M.F} (hu : IsRenamingInvariant u) :
    (D.B (.refl ℕ)).SuccCondition u := by
  refine (D.B _).succCondition_4 (fun d hd => ?_) fun φ hφ => ?_
  · have hf := DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear (ι := .refl ℕ) hd
    rw [D.link _ 1 d DupNamespaceIsDenseTheory.constIndicatorBase hd, matrixIdentity, ((D.eqvRefl DupNamespaceIsDenseTheory.constIndicatorBase).isCentered _ hf).matrixEqZero_10
      (((D.eqv 1 DupNamespaceIsDenseTheory.constIndicatorBase).aevalEqU hf).monoSubsetUnionLeft hf.1) hu]
  · obtain ⟨n, hn⟩ := (DupNamespaceIsDenseTheory.atTopRange hφ).exists
    rw [show (D.B _).H 1 φ = DupNamespaceIsDenseTheory.formsInProof_2 W (.refl ℕ) (Finset.range n) φ from
      D.H_one _ φ n (DupNamespaceIsDenseTheory.finsuppEqZero.1 hn) hφ.1, matrixIdentity,
      (DupNamespaceIsDenseTheory.matrixConditionForms _ φ).matrixEqZero_10 ⟨_, DupNamespaceIsDenseTheory.formsInProof_3 _ φ⟩ hu]

section MvPolynomialPolynomialConstBallData

variable (D : PrimeDigitModel W) {e e' : MixedSampleSpace → ZMod p} {γ γ' : ℝ → ℝ≥0}

variable (he : IsUniformLocal (pairVariables e e')) (hγ : IsBoundedWeight p γ) (C : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p))

include he hγ

theorem indicatorIdentityEqIntegral : radius (fibZMod p C (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s) ^ 2 =
    ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, hg⟩ := indicatorIdentityEqRefl_2 D he
  simp only [hg γ hγ, ← actSubmoduleGt]
  rw [← matrixEqPow, matrixIdentity_11, matrixEqPow, ← D.m_B (.refl ℕ)]
  exact (powEqIntegral_2 C).choose_spec.2.2 _ _ _ _ DupNamespaceIsDenseTheory.linearIndependentZMod_3 γ hγ s

theorem indicatorIdentityIdentity_5 (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    fibZMod p C (fun v => D.weightedFiltration (γ + γ') (onePointZMod e e' v)) s =
      fibZMod p C (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s ⊞₂
        fibZMod p C (fun v => D.weightedFiltration γ' (onePointZMod e e' v)) s := by
  obtain ⟨g, hg⟩ := indicatorIdentityEqRefl_2 D he
  simp only [hg _ hγ, hg _ hγ', hg _ (hγ.add hγ'), ← actSubmoduleGt]
  rw [(D.B _).addIdentity_82 DupNamespaceIsDenseTheory.linearIndependentZMod_3 hγ hγ' h0, isometrySmulLipschitzWithEq]

theorem matrixConditionGtIndicatorIdentity : IsPolarToInvariants (fibZMod p C (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s) := by
  classical
  obtain ⟨g, hg⟩ := indicatorIdentityEqRefl_2 D he
  simp only [hg γ hγ, ← actSubmoduleGt]
  refine IsPolarToInvariants.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, hC⟩
  · rw [emptyEqZero_2, matrixEqZero_2]
  have h := ((D.B _).indicatorIdentityIdentity DupNamespaceIsDenseTheory.linearIndependentZMod_3 hγ C (fun v => if v = a then u else 0)
    (fun v _ => by split_ifs; exacts [reflSuccCondition D hu, (D.B _).succCondition.cone.zero]) s).2
  rw [invFunMemMapEq hC (fun v _ hvImpl => ite_eq_right_iff.2 fun h => absurd h hvImpl),
    ite_eq_left_iff.2 fun h => absurd rfl h] at h
  exact h.le

omit [W.IsDense] in
theorem submoduleMatrixIndicatorIdentity (v : OnePoint (ZMod p)) : IsFixedByStabilizer (pairVariables e e') (D.weightedFiltration γ (onePointZMod e e' v)) :=
  ((D.eqv γ hγ).aevalEqU ((zModInfty he v).1.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.fst (ZMod p) (ZMod p))
    Prod.fst_surjective))).mono fun ω ω' h => congrArg Prod.fst ((zModInfty he v).2.1 ω ω' h)

omit [W.IsDense] in
theorem submoduleMatrixGtIndicatorIdentity_2 : IsFixedByStabilizer (pairVariables e e') (fibZMod p C (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s) :=
  (submoduleMatrix_36 (pairVariables e e')).fib C _ s fun v _ => submoduleMatrixIndicatorIdentity D he hγ v

theorem indicatorIdentityIdentity_7 :
    D.weightedFiltration γ (onePointZMod e e' s) ⊞₂ D.weightedFiltration γ (onePointZMod_2 e e' s) = D.weightedFiltration γ e ⊞₂ D.weightedFiltration γ e' := by
  obtain ⟨g, hg⟩ := indicatorIdentityEqRefl_2 D he
  have hvImpl := hg γ hγ
  induction s using OnePoint.rec with
  | infty => exact boxMidIdentityEq _ _
  | coe t =>
    have h₀ : D.weightedFiltration γ e = _ := (funext fun ω => by simp [onePointZMod] :
      onePointZMod e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e) ▸ hvImpl ((0 : ZMod p) : OnePoint (ZMod p))
    rw [hvImpl, show D.weightedFiltration γ (onePointZMod_2 e e' (t : OnePoint (ZMod p))) = _ from hvImpl OnePoint.infty, h₀,
      show D.weightedFiltration γ e' = _ from hvImpl OnePoint.infty, ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq]
    congr 1
    rcases eq_or_ne t 0 with rfl | ht
    · rfl
    have hind : LinearIndependent (ZMod p) ![ResidueGeometry.e p 0, t • ResidueGeometry.e p 1] :=
      LinearIndependent.pair_iff.2 fun a b hab => by
        simpa [ht] using LinearIndependent.pair_iff.1 (DupNamespaceIsDenseTheory.linearIndependentZMod_3 (p := p)) a (b * t)
          (by rwa [mul_smul])
    simp only [onePointZMod_9]
    rw [← (D.B _).smulEqSmulEq hγ ht (ResidueGeometry.e p 1), (D.B _).addIdentity_9 hγ hind, zero_smul, add_zero]

end MvPolynomialPolynomialConstBallData

section Frames

variable {n : ℕ}

omit [W.IsDense] in
theorem SubmoduleZModFlatFlatData.onePointZModMem {D : PrimeDigitModel W} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {𝒦 : Set W.M.F}
    (h : SubmoduleZModFlatFlatData D ![E₁, E₂] 𝒦) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) :
    ResidueGeometry.digitFiltration D n γ E₁ ∈ 𝒦 ∧ ResidueGeometry.digitFiltration D n γ E₂ ∈ 𝒦 :=
  ⟨h.spanRange_2 hγ 0, h.spanRange_2 hγ 1⟩

def onePointZMod_19 (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]

def submoduleZMod_52 (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : MixedSampleSpace → ZMod (p ^ n) :=
  submoduleZMod_33 (onePointZMod_19 _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem isUnitInProof_41 (R : Type) [CommRing R] (s : OnePoint (ZMod p)) :
    IsUnit (onePointZMod_19 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]; cases s <;> simp [onePointZMod_19]

omit [Fact p.Prime] in
theorem framesEq {R : Type} [CommRing R] (E₁ E₂ : MixedSampleSpace → R) (s : OnePoint (ZMod p)) :
    natDegreeNeEval (onePointZMod_19 R s 0) ![E₁, E₂] = onePointZMod E₁ E₂ s ∧
      natDegreeNeEval (onePointZMod_19 R s 1) ![E₁, E₂] = onePointZMod_2 E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [natDegreeNeEval, onePointZMod_19, onePointZMod, onePointZMod_2]

variable (E₁ E₂ : MixedSampleSpace → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))

theorem zModIdentity_35 {i : ℕ} (hi : i < n + 1) :
    digitAt p i ∘ submoduleZMod_52 E₁ E₂ s = onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) s := by
  rw [submoduleZMod_52, zModEqSubmoduleZMod _ _ hi]
  funext ω
  cases s with
  | infty => simp [submoduleZMod_14, natDegreeNeEval, onePointZMod_19, onePointZMod, zModIdentity_12]
  | coe x =>
    simp [submoduleZMod_14, natDegreeNeEval, onePointZMod_19, onePointZMod, zModIdentity_12]
    left
    rw [ZMod.cast_eq_val x, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt,
      ZMod.natCast_zmod_val]
    exact (ZMod.val_lt x).trans_le (Nat.le_self_pow (by omega) p)

omit [Fact p.Prime] in
theorem zModIdentity_49 (i : ℕ) :
    digitAt p i ∘ onePointZMod_2 E₁ E₂ s = onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) s := by
  cases s <;> rfl

private theorem submoduleZModIdentity_20 : submoduleZMod_33 (onePointZMod_19 _ s 1) ![E₁, E₂] = onePointZMod_2 E₁ E₂ s := by
  funext ω
  refine (bijectiveGtZMod (p := p) (n + 1)).1 (funext fun k => ?_)
  have h := congrFun (zModEqSubmoduleZMod (onePointZMod_19 _ s 1) ![E₁, E₂] k.2) ω
  simp only [Function.comp_apply] at h ⊢
  rw [h]
  cases s <;> simp [submoduleZMod_14, natDegreeNeEval, onePointZMod_19, onePointZMod_2, zModIdentity_12]

theorem submoduleZMod_51 : PolynomialIdentityCondition_2 ![E₁, E₂] ![submoduleZMod_52 E₁ E₂ s, onePointZMod_2 E₁ E₂ s] := by
  convert submoduleZModGt_4 ![E₁, E₂] (isUnitInProof_41 _ s) using 1
  funext α
  fin_cases α
  exacts [rfl, (submoduleZModIdentity_20 E₁ E₂ s).symm]

variable {E₁ E₂} {D : PrimeDigitModel W} (hE : IsUniformLocal (pairVariables E₁ E₂))

include hE

theorem submoduleZMod_50 : IsUniformLocal (pairVariables (submoduleZMod_52 E₁ E₂ s) (onePointZMod_2 E₁ E₂ s)) :=
  coordGt_2.1 ((submoduleZMod_51 E₁ E₂ s).valuationIdentity_2 (coordGt_2.2 hE))

theorem zMod_31 {i : ℕ} (hi : i < n + 1) : IsUniformLocal (pairVariables (digitAt p i ∘ E₁) (digitAt p i ∘ E₂)) :=
  (zModGt (coordGt_2.2 hE)).comp (cardEqFintypeCardCardSubtype
    ((Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (0, ⟨i, hi⟩)).prod
      (Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (1, ⟨i, hi⟩)))
    fun idealQuotient => ⟨fun a => if a.1 = 0 then idealQuotient.1 else idealQuotient.2, by simp⟩)

theorem transcendentalEqAdjoin (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i))
    (hγ' : ∀ i, IsBoundedWeight p (γ' i)) {x y : W.M.F} (hx : IsFixedByStabilizer (onePointZMod E₁ E₂ s) x)
    (hy : IsFixedByStabilizer (onePointZMod_2 E₁ E₂ s) y)
    (casesZero : IsAsymptotic (truncEntropySum W _ (onePointZMod E₁ E₂ s)) x (digitFiltration D _ γ (onePointZMod E₁ E₂ s)))
    (ny : IsAsymptotic (truncEntropySum W _ (onePointZMod_2 E₁ E₂ s)) y (digitFiltration D _ γ' (onePointZMod_2 E₁ E₂ s))) :
    IsAsymptotic (spanUniv_4 W _ ![E₁, E₂]) (x ⊞₂ y)
      (digitFiltration D _ γ (submoduleZMod_52 E₁ E₂ s) ⊞₂ digitFiltration D _ γ' (onePointZMod_2 E₁ E₂ s)) := by
  have hl := framesEq E₁ E₂ s
  simpa only [spanIdentity_23, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    submoduleZModIdentity_20, submoduleZMod_52] using spanUnivGtAdd (D := D) (coordGt_2.2 hE)
      (isUnitInProof_41 _ s) (γ := ![γ, γ']) (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (x := ![x, y])
      (Fin.forall_fin_two.2 ⟨hl.1 ▸ hx, hl.2 ▸ hy⟩) (Fin.forall_fin_two.2 ⟨hl.1 ▸ casesZero, hl.2 ▸ ny⟩) hp

theorem submoduleZModIdentity_3 {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, IsBoundedWeight p (δ i)) :
    digitFiltration D _ δ (submoduleZMod_52 E₁ E₂ s) ⊞₂ digitFiltration D _ δ (onePointZMod_2 E₁ E₂ s) =
      digitFiltration D _ δ E₁ ⊞₂ digitFiltration D _ δ E₂ := by
  obtain ⟨K₁, h₁⟩ := existsFlatIndicatorIdentity D (coordGt_2.2 hE)
  obtain ⟨K₂, h₂⟩ := existsFlatIndicatorIdentity D (coordGt_2.2 (submoduleZMod_50 s hE))
  have hb {F K} (h : SubmoduleZModFlatFlatData D F K) (a : Fin 2) (i) (hi : i ∈ Finset.range (n + 1)) :
      D.weightedFiltration (δ i) (digitAt p i ∘ F a) ∈ K := h.indicatorIdentity (hδ i) a i (Finset.mem_range.1 hi)
  refine (h₂.flat.spanIdentity_5 (hb h₂ 0) (hb h₂ 1)).symm.trans
    ((spanIdentity fun i hi => ?_).trans (h₁.flat.spanIdentity_5 (hb h₁ 0) (hb h₁ 1)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [zModIdentity_35 E₁ E₂ s (Finset.mem_range.1 hi), zModIdentity_49]
  exact indicatorIdentityIdentity_7 D (zMod_31 hE (Finset.mem_range.1 hi)) (hδ i) s

end Frames

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
