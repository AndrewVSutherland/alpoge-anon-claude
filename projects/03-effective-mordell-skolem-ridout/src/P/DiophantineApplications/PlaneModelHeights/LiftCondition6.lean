module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
public import P.DiophantineApplications.PlaneModelHeights.Constants
public import P.DiophantineApplications.PlaneModelHeights.CNeHeight
public import P.DiophantineApplications.PlaneModelHeights.ValueIdentity

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData
open DetEqSumMulAdjugateRowUpdateRowTheory EvalEvalAlgebraMapSelfTheory


private lemma hspanFinrankEqZero (hVMemL : DerivationValuationCondition) (flatAlgebraMap : CharZeroLinearIndependentCondition) (hspanFinrank_4 : EtaleCoordinatesFrameCurParData hspanFinrank)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K) (y : K) (H : ℝ)
    (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type) [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M))
    (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier) (x : M → pointsImpl F K) (z : PointImpl P.L F) (i₀ : M)
    (hK : IsCurveFunctionField F K) (hsmImpl : 𝓑.SmoothImpl) (hi₀ : i₀ ∉ insert o (Set.range j))
    (hplImpl : ∀ i, MvPolynomialLenData 𝓑 y H (x i)) (hz : DerivationPointPointsErrData P z (Sum.elim q x))
    (hdetImpl : (Matrix.of fun b c => valueImpl (x (j c)) (𝓑.s b)).det ≠ 0)
    (hsMem : ∀ a, z.val (subalgebraOpensDualNumber P j a o) ≠ 0)
    (hgood : ∀ i ∉ insert o (Set.range j),
      z.val (subalgebraOpensDualNumber P j a₀ i) ≠ 0 ∧ z.val (valuationIdentity_5 P j o a₀ a₁ i) ≠ 0) :
    ∃ (subgroupInProof_8 : F[X][X]) (existsSubalgebraIsAlgebraic spanUniv_3 : K) (e : ℕ) (eqv : Fin (functionFieldGenus F K) ≃ 𝓑.CardCarrier),
      e ≤ hspanFinrank (functionFieldGenus F K) ∧
      IsModel subgroupInProof_8 existsSubalgebraIsAlgebraic spanUniv_3 ∧ DegreeLe subgroupInProof_8 (hspanFinrank (functionFieldGenus F K)) ∧ subgroupInProof_8.IsPrimitive ∧
      ∀ i ∉ insert o (Set.range j), subgroupInProof_8.evalEval (z.val (matrixIdentity_3 P j o a₀ a₁ i))
        (∑ a : Fin (functionFieldGenus F K), (e : F) ^ (a : ℕ) *
          (z.val (valuationIdentity_5 P j o a₀ a₁ i₀) / z.val (valuationIdentity_5 P j o a₀ a₁ i) *
            z.val (matrixIdentity_3 P j o a₀ (eqv a) i))) = 0 := by
  classical
  have hφ : ∀ i, ∃ φ : (x i).1 →+* F, (∀ f : (x i).1, φ f = valueImpl (x i) f) ∧
      (∀ c : F, valueImpl (x i) (algebraMap F K c) = c) ∧ ∀ f, valueImpl (x i) f ≠ 0 → f⁻¹ ∈ (x i).1 :=
    fun i => (hVMemL F K).1 (x i)
  choose φ incInProof hφc hInjectiveEqMvPolynomial using hφ
  obtain ⟨hFieldIdentity_2, -, -, hgen, hbij⟩ := flatAlgebraMap F K 𝓑
  have hToNatIdentity : functionFieldGenus F K = Fintype.card 𝓑.CardCarrier := hgen hsmImpl
  have hKaehlerDifferentialIdentity_5 : ∀ g : K, KaehlerDifferential.D F K g = 𝓑.D g • KaehlerDifferential.D F K 𝓑.t :=
      fun g => by
    obtain ⟨h, hh⟩ := hbij.2 (KaehlerDifferential.D F K g)
    have := congrArg 𝓑.D.liftKaehlerDifferential hh
    simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, 𝓑.hOneIdentity, smul_eq_mul,
      mul_one] at this
    rw [← hh, this]
  have ht_mem : ∀ i, 𝓑.t ∈ (x i).1 := fun i => ((hplImpl i).2.2 𝓑.t (Or.inl rfl)).1
  have hs_mem : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem (ht_mem i) _) ((hplImpl i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have hHsMemIdentity : ∀ i b, 𝓑.D (𝓑.s b) ∈ (x i).1 := fun i b => (hplImpl i).1 _ (hs_mem i b)
  have hAlgebraMapIdentity_205 : ∀ i (c : F), algebraMap F K c ∈ (x i).1 := fun i c => (x i).2.1 c
  have periodPair : ∀ i b, P.x (.inr i) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.s b)) = valueImpl (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) _ (hs_mem i b)
  have hInrMembership_2 : ∀ i b, P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) = valueImpl (x i) (𝓑.D (𝓑.s b)) :=
    fun i b => hz.mem (.inr i) _ (hHsMemIdentity i b)
  set V : Matrix 𝓑.CardCarrier 𝓑.CardCarrier F := Matrix.of fun b c => valueImpl (x (j c)) (𝓑.s b) with hV
  have hγ : ∀ a b, matrixInlIdentity P j a b ∈ z.A ∧ z.val (matrixInlIdentity P j a b) = V⁻¹ a b := by
    intro a b
    let ExpIdentityCarrier_2 : Matrix 𝓑.CardCarrier 𝓑.CardCarrier z.A := fun b' c => ⟨inlIdentity P (.inr (j c)) b', (periodPair (j c) b').1⟩
    have h2 : z.φ.mapMatrix ExpIdentityCarrier_2 = V := by
      ext b' c
      change z.φ ⟨_, (periodPair (j c) b').1⟩ = valueImpl (x (j c)) (𝓑.s b')
      rw [← pointEq_2 z (periodPair (j c) b').1]
      exact (periodPair (j c) b').2
    have hRangeNotMem : z.val (ExpIdentityCarrier_2.det : P.L) = V.det := by
      rw [pointEq_2 z ExpIdentityCarrier_2.det.2, ← h2, ← RingHom.map_det]
    have hinv : (ExpIdentityCarrier_2.det : P.L)⁻¹ ∈ z.A := hz.inv _ ExpIdentityCarrier_2.det.2 (by rw [hRangeNotMem]; exact hdetImpl)
    have hdc : matrixInlIdentity P j a b = (ExpIdentityCarrier_2.det : P.L)⁻¹ * (ExpIdentityCarrier_2.adjugate a b : P.L) := by
      have h1 : (Matrix.of fun b' c => inlIdentity P (.inr (j c)) b') = z.A.subtype.mapMatrix ExpIdentityCarrier_2 := rfl
      simp only [matrixInlIdentity, h1, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
        Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [hdc]
    refine ⟨mul_mem hinv (ExpIdentityCarrier_2.adjugate a b).2, ?_⟩
    rw [mulIdentity_805 z hinv (ExpIdentityCarrier_2.adjugate a b).2,
      mulIdentityMulInvCancelEq z ExpIdentityCarrier_2.det.2 hinv (by rw [hRangeNotMem]; exact hdetImpl), hRangeNotMem,
      pointEq_2 z (ExpIdentityCarrier_2.adjugate a b).2, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul, ← h2, ← RingHom.map_adjugate]
    rfl
  have hCombEqSubMem : ∀ a i, subalgebraOpensDualNumber P j a i ∈ z.A ∧
      z.val (subalgebraOpensDualNumber P j a i) = ∑ b, V⁻¹ a b * valueImpl (x i) (𝓑.s b) := by
    intro a i
    have h := sumIdentity_394 z Finset.univ (fun b => matrixInlIdentity P j a b * inlIdentity P (.inr i) b)
      (fun b _ => mul_mem (hγ a b).1 (periodPair i b).1)
    refine ⟨h.1, ?_⟩
    rw [subalgebraOpensDualNumber, h.2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mulIdentity_805 z (b := inlIdentity P (.inr i) b) (hγ a b).1 (periodPair i b).1, (hγ a b).2]
    exact congrArg (V⁻¹ a b * ·) (periodPair i b).2
  have hRangeNotMem_2 : ∀ a, ∀ i ∉ Set.range j, P.pd (.inr i) (subalgebraOpensDualNumber P j a i) ∈ z.A ∧
      z.val (P.pd (.inr i) (subalgebraOpensDualNumber P j a i)) = ∑ b, V⁻¹ a b * valueImpl (x i) (𝓑.D (𝓑.s b)) := by
    intro a i hi
    rw [InjectiveConstrOfLinearIndependentTheory.inrIdentity_8 P j hi]
    have h := sumIdentity_394 z Finset.univ (fun b => matrixInlIdentity P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)))
      (fun b _ => mul_mem (hγ a b).1 (hInrMembership_2 i b).1)
    refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun b _ => ?_)⟩
    rw [mulIdentity_805 z (hγ a b).1 (hInrMembership_2 i b).1, (hγ a b).2, (hInrMembership_2 i b).2]
  let l : 𝓑.CardCarrier → K := fun a => ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.s b
  have hl : ∀ a i, l a ∈ (x i).1 ∧ valueImpl (x i) (l a) = z.val (subalgebraOpensDualNumber P j a i) := by
    intro a i
    have h := valueIdentity_23 (incInProof i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.s b)
      (fun b _ => mul_mem (hAlgebraMapIdentity_205 i _) (hs_mem i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(hCombEqSubMem a i).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [valueIdentity_9 (incInProof i) (hAlgebraMapIdentity_205 i _) (hs_mem i b), hφc]
  have hAlgebraMapIdentity_233 : ∀ a, 𝓑.D (l a) = ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b) := by
    intro a
    simp only [l, map_sum, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
      add_zero]
  have hDl : ∀ a, ∀ i ∉ Set.range j, 𝓑.D (l a) ∈ (x i).1 ∧
      valueImpl (x i) (𝓑.D (l a)) = z.val (P.pd (.inr i) (subalgebraOpensDualNumber P j a i)) := by
    intro a i hi
    rw [hAlgebraMapIdentity_233]
    have h := valueIdentity_23 (incInProof i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b))
      (fun b _ => mul_mem (hAlgebraMapIdentity_205 i _) (hHsMemIdentity i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(hRangeNotMem_2 a i hi).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [valueIdentity_9 (incInProof i) (hAlgebraMapIdentity_205 i _) (hHsMemIdentity i b), hφc]
  have hHsMem_2 : ∀ a i, z.val (subalgebraOpensDualNumber P j a i) ≠ 0 → (subalgebraOpensDualNumber P j a i)⁻¹ ∈ z.A ∧
      z.val (subalgebraOpensDualNumber P j a i)⁻¹ = (z.val (subalgebraOpensDualNumber P j a i))⁻¹ := fun a i h =>
    ⟨hz.inv _ (hCombEqSubMem a i).1 h, mulIdentityMulInvCancelEq z (hCombEqSubMem a i).1 (hz.inv _ (hCombEqSubMem a i).1 h) h⟩
  have logHeightLeNum : ∀ a i, z.val (subalgebraOpensDualNumber P j a₀ i) ≠ 0 → matrixIdentity_3 P j o a₀ a i ∈ z.A ∧
      z.val (matrixIdentity_3 P j o a₀ a i) = z.val (subalgebraOpensDualNumber P j a i) / z.val (subalgebraOpensDualNumber P j a o) /
        (z.val (subalgebraOpensDualNumber P j a₀ i) / z.val (subalgebraOpensDualNumber P j a₀ o)) := by
    intro a i hi
    obtain ⟨m1, v1⟩ := hHsMem_2 a o (hsMem a)
    obtain ⟨prodEqMul, v2⟩ := hHsMem_2 a₀ o (hsMem a₀)
    have maxLeMaxRightMap : subalgebraOpensDualNumber P j a₀ i * (subalgebraOpensDualNumber P j a₀ o)⁻¹ ∈ z.A := mul_mem (hCombEqSubMem a₀ i).1 prodEqMul
    have v3 : z.val (subalgebraOpensDualNumber P j a₀ i * (subalgebraOpensDualNumber P j a₀ o)⁻¹) ≠ 0 := by
      rw [mulIdentity_805 z (hCombEqSubMem a₀ i).1 prodEqMul, v2]
      exact mul_ne_zero hi (inv_ne_zero (hsMem a₀))
    have modelInProof := hz.inv _ maxLeMaxRightMap v3
    have e : matrixIdentity_3 P j o a₀ a i = subalgebraOpensDualNumber P j a i * (subalgebraOpensDualNumber P j a o)⁻¹ *
        (subalgebraOpensDualNumber P j a₀ i * (subalgebraOpensDualNumber P j a₀ o)⁻¹)⁻¹ := by
      simp only [matrixIdentity_3, div_eq_mul_inv]
    rw [e]
    refine ⟨mul_mem (mul_mem (hCombEqSubMem a i).1 m1) modelInProof, ?_⟩
    rw [mulIdentity_805 z (mul_mem (hCombEqSubMem a i).1 m1) modelInProof, mulIdentity_805 z (hCombEqSubMem a i).1 m1, mulIdentityMulInvCancelEq z maxLeMaxRightMap modelInProof v3,
      mulIdentity_805 z (hCombEqSubMem a₀ i).1 prodEqMul, v1, v2]
    simp only [div_eq_mul_inv]
  have hRange_4 : ∀ i, i ≠ o → i ∉ Set.range j → subalgebraOpensDualNumber P j a₀ i ≠ 0 →
      subalgebraOpensDualNumber P j a₁ o ≠ 0 → subalgebraOpensDualNumber P j a₀ o ≠ 0 →
      valuationIdentity_5 P j o a₀ a₁ i * subalgebraOpensDualNumber P j a₀ i ^ 3 * subalgebraOpensDualNumber P j a₁ o =
        subalgebraOpensDualNumber P j a₀ o * (P.pd (.inr i) (subalgebraOpensDualNumber P j a₁ i) * subalgebraOpensDualNumber P j a₀ i -
          subalgebraOpensDualNumber P j a₁ i * P.pd (.inr i) (subalgebraOpensDualNumber P j a₀ i)) := by
    intro i inlInProof_59 hi h0 h1 h2
    have hr : matrixIdentity_3 P j o a₀ a₁ i =
        subalgebraOpensDualNumber P j a₀ o / subalgebraOpensDualNumber P j a₁ o * subalgebraOpensDualNumber P j a₁ i / subalgebraOpensDualNumber P j a₀ i := by
      simp only [matrixIdentity_3, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    have hκ : P.pd (.inr i) (subalgebraOpensDualNumber P j a₀ o / subalgebraOpensDualNumber P j a₁ o) = 0 := by
      simp [Derivation.leibniz_div, InjectiveConstrOfLinearIndependentTheory.inrEqZero_10 P j hi inlInProof_59]
    rw [valuationIdentity_5, hr, Derivation.leibniz_div, Derivation.leibniz, hκ]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have hINeRange : ∀ i ∉ insert o (Set.range j), i ≠ o ∧ i ∉ Set.range j := fun i hi =>
    ⟨fun h => hi (h ▸ Set.mem_insert _ _), fun h => hi (Set.mem_insert_of_mem _ h)⟩
  have equationInProof : ∀ i ∉ insert o (Set.range j), valuationIdentity_5 P j o a₀ a₁ i ∈ z.A ∧
      z.val (valuationIdentity_5 P j o a₀ a₁ i) * z.val (subalgebraOpensDualNumber P j a₀ i) ^ 3 * z.val (subalgebraOpensDualNumber P j a₁ o) =
        z.val (subalgebraOpensDualNumber P j a₀ o) * (z.val (P.pd (.inr i) (subalgebraOpensDualNumber P j a₁ i)) *
          z.val (subalgebraOpensDualNumber P j a₀ i) - z.val (subalgebraOpensDualNumber P j a₁ i) *
            z.val (P.pd (.inr i) (subalgebraOpensDualNumber P j a₀ i))) := by
    intro i hi
    obtain ⟨inlInProof_59, hij⟩ := hINeRange i hi
    have h0 := (hgood i hi).1
    have matrixInProof_6 := (logHeightLeNum a₁ i h0).1
    have auxTerm := (hHsMem_2 a₀ i h0).1
    have ms : valuationIdentity_5 P j o a₀ a₁ i ∈ z.A := by
      rw [valuationIdentity_5, div_eq_mul_inv]
      exact mul_mem (hz.intermediateFieldAlgebraicNumbers _ _ matrixInProof_6) auxTerm
    refine ⟨ms, ?_⟩
    have e := congrArg z.val (hRange_4 i inlInProof_59 hij (aNeZero_5 z h0)
      (aNeZero_5 z (hsMem a₁))
      (aNeZero_5 z (hsMem a₀)))
    have m0 := (hCombEqSubMem a₀ i).1
    have m1 := (hCombEqSubMem a₁ i).1
    have p0 := (hRangeNotMem_2 a₀ i hij).1
    have p1 := (hRangeNotMem_2 a₁ i hij).1
    rwa [mulIdentity_805 z (mul_mem ms (pow_mem m0 3)) (hCombEqSubMem a₁ o).1, mulIdentity_805 z ms (pow_mem m0 3),
      powIdentity_339 z m0, mulIdentity_805 z (hCombEqSubMem a₀ o).1 (sub_mem (mul_mem p1 m0) (mul_mem m1 p0)),
      subIdentity_158 z (mul_mem p1 m0) (mul_mem m1 p0), mulIdentity_805 z p1 m0, mulIdentity_805 z m1 p0] at e
  set κ : F := z.val (subalgebraOpensDualNumber P j a₀ o) / z.val (subalgebraOpensDualNumber P j a₁ o) with hκ
  set existsSubalgebraIsAlgebraic : K := algebraMap F K κ * l a₁ / l a₀ with htsImpl
  have hAlgebraMapNeZero : ∀ i ∉ insert o (Set.range j), valueImpl (x i) (l a₀) ≠ 0 := fun i hi => by
    rw [(hl a₀ i).2]
    exact (hgood i hi).1
  have integerInProof_23 : l a₀ ≠ 0 := aNeZero_6 (incInProof i₀) (hAlgebraMapNeZero i₀ hi₀)
  have hInsertRange : ∀ i ∉ insert o (Set.range j), (l a₀)⁻¹ ∈ (x i).1 ∧
      valueImpl (x i) (l a₀)⁻¹ = (valueImpl (x i) (l a₀))⁻¹ := fun i hi =>
    ⟨hInjectiveEqMvPolynomial i _ (hAlgebraMapNeZero i hi), valueIdentity_8 (incInProof i) (hl a₀ i).1 (hInjectiveEqMvPolynomial i _ (hAlgebraMapNeZero i hi)) (hAlgebraMapNeZero i hi)⟩
  have hInsertRange_2 : ∀ i ∉ insert o (Set.range j), existsSubalgebraIsAlgebraic ∈ (x i).1 ∧
      valueImpl (x i) existsSubalgebraIsAlgebraic = z.val (matrixIdentity_3 P j o a₀ a₁ i) := by
    intro i hi
    have e : existsSubalgebraIsAlgebraic = algebraMap F K κ * l a₁ * (l a₀)⁻¹ := by rw [htsImpl, div_eq_mul_inv]
    rw [e]
    have m := mul_mem (hAlgebraMapIdentity_205 i κ) (hl a₁ i).1
    refine ⟨mul_mem m (hInsertRange i hi).1, ?_⟩
    rw [valueIdentity_9 (incInProof i) m (hInsertRange i hi).1, valueIdentity_9 (incInProof i) (hAlgebraMapIdentity_205 i κ) (hl a₁ i).1, hφc,
      (hInsertRange i hi).2, (hl a₁ i).2, (hl a₀ i).2, (logHeightLeNum a₁ i (hgood i hi).1).2, hκ]
    have := hsMem a₀
    have := hsMem a₁
    have := (hgood i hi).1
    field_simp
  have hPowIdentity_508 : 𝓑.D existsSubalgebraIsAlgebraic * l a₀ ^ 2 =
      algebraMap F K κ * (𝓑.D (l a₁) * l a₀ - l a₁ * 𝓑.D (l a₀)) := by
    rw [htsImpl, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have hInsertRange_3 : ∀ i ∉ insert o (Set.range j), 𝓑.D existsSubalgebraIsAlgebraic ∈ (x i).1 ∧
      valueImpl (x i) (𝓑.D existsSubalgebraIsAlgebraic) = z.val (valuationIdentity_5 P j o a₀ a₁ i) * z.val (subalgebraOpensDualNumber P j a₀ i) := by
    intro i hi
    obtain ⟨inlInProof_59, hij⟩ := hINeRange i hi
    have explicitBounds_10 := (hplImpl i).1 _ (hInsertRange_2 i hi).1
    refine ⟨explicitBounds_10, ?_⟩
    have e := congrArg (valueImpl (x i)) hPowIdentity_508
    obtain ⟨m0, v0⟩ := hl a₀ i
    obtain ⟨m1, v1⟩ := hl a₁ i
    obtain ⟨d0, finsuppStrictBound⟩ := hDl a₀ i hij
    obtain ⟨d1, w1Impl⟩ := hDl a₁ i hij
    rw [valueIdentity_9 (incInProof i) explicitBounds_10 (pow_mem m0 2), valueIdentity_34 (incInProof i) m0,
      valueIdentity_9 (incInProof i) (hAlgebraMapIdentity_205 i κ) (sub_mem (mul_mem d1 m0) (mul_mem m1 d0)), hφc,
      valueIdentity_35 (incInProof i) (mul_mem d1 m0) (mul_mem m1 d0), valueIdentity_9 (incInProof i) d1 m0,
      valueIdentity_9 (incInProof i) m1 d0, v0, v1, finsuppStrictBound, w1Impl] at e
    have hs := (equationInProof i hi).2
    have h0 := (hgood i hi).1
    have h1 := hsMem a₁
    have h2 := hsMem a₀
    rw [hκ] at e
    have key : (valueImpl (x i) (𝓑.D existsSubalgebraIsAlgebraic) - z.val (valuationIdentity_5 P j o a₀ a₁ i) * z.val (subalgebraOpensDualNumber P j a₀ i)) *
        (z.val (subalgebraOpensDualNumber P j a₀ i) ^ 2 * z.val (subalgebraOpensDualNumber P j a₁ o)) = 0 := by
      field_simp at e
      linear_combination e - hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero _ h0) h1))
  have hHsMem : 𝓑.D existsSubalgebraIsAlgebraic ≠ 0 := aNeZero_6 (incInProof i₀) (by
    rw [(hInsertRange_3 i₀ hi₀).2]
    exact mul_ne_zero (hgood i₀ hi₀).2 (hgood i₀ hi₀).1)
  have htrImpl : Transcendental F existsSubalgebraIsAlgebraic := fun halg => by
    obtain ⟨c, hc⟩ := hK.2 _ halg
    exact hHsMem (by rw [← hc]; exact 𝓑.D.map_algebraMap c)
  have hreg : ∀ (c : F) (a : 𝓑.CardCarrier),
      (algebraMap F K c * l a) • KaehlerDifferential.D F K 𝓑.t ∈ regularDifferentials F K := by
    intro c a
    simp only [l, Finset.mul_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← mul_assoc, ← map_mul, mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (hsmImpl b)
  have hMulEqAlgebraMap_3 : ∀ (f : K) (c : F) (a : 𝓑.CardCarrier), f * 𝓑.D existsSubalgebraIsAlgebraic = algebraMap F K c * l a →
      RelIndexCondition F existsSubalgebraIsAlgebraic f := fun f c a hf => by
    unfold RelIndexCondition
    rw [hKaehlerDifferentialIdentity_5 existsSubalgebraIsAlgebraic, smul_smul, hf]
    exact hreg c a
  set s : K := l a₀ / 𝓑.D existsSubalgebraIsAlgebraic with hs_defImpl
  have hs0 : s ≠ 0 := div_ne_zero integerInProof_23 hHsMem
  have hSmulEqBy : RelIndexCondition F existsSubalgebraIsAlgebraic s :=
    hMulEqAlgebraMap_3 s 1 a₀ (by rw [hs_defImpl, div_mul_cancel₀ _ hHsMem, map_one, one_mul])
  have hMulIdentity_483 : RelIndexCondition F existsSubalgebraIsAlgebraic (existsSubalgebraIsAlgebraic * s) := hMulEqAlgebraMap_3 _ κ a₁ (by
    rw [hs_defImpl, mul_assoc, div_mul_cancel₀ _ hHsMem, htsImpl, div_mul_cancel₀ _ integerInProof_23])
  set scale : 𝓑.CardCarrier → F := fun a => z.val (valuationIdentity_5 P j o a₀ a₁ i₀) * z.val (subalgebraOpensDualNumber P j a₀ o) /
    z.val (subalgebraOpensDualNumber P j a o) with hsMem_2
  have evalEqNatDegree : ∀ a, scale a ≠ 0 := fun a =>
    div_ne_zero (mul_ne_zero (hgood i₀ hi₀).2 (hsMem a₀)) (hsMem a)
  set σ' : 𝓑.CardCarrier → K := fun a => algebraMap F K (scale a) * l a / 𝓑.D existsSubalgebraIsAlgebraic with cardCarrierAlgebraMap
  have hScaleIdentity : ∀ a, RelIndexCondition F existsSubalgebraIsAlgebraic (σ' a) := fun a => hMulEqAlgebraMap_3 _ (scale a) a (div_mul_cancel₀ _ hHsMem)
  have hLinearIndependentEqBy_9 : LinearIndependent F σ' := by
    rw [Fintype.linearIndependent_iff] at hFieldIdentity_2 ⊢
    intro g hg a
    have h1 : ∀ a, g a • σ' a * 𝓑.D existsSubalgebraIsAlgebraic = ∑ b, algebraMap F K (g a * scale a * V⁻¹ a b) * 𝓑.s b := by
      intro a
      rw [smul_mul_assoc, cardCarrierAlgebraMap, div_mul_cancel₀ _ hHsMem, Algebra.smul_def, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_mul]
      ring
    have h2 : ∑ b, (∑ a, g a * scale a * V⁻¹ a b) • 𝓑.s b = 0 := by
      have h3 : (∑ a, g a • σ' a) * 𝓑.D existsSubalgebraIsAlgebraic = 0 := by rw [hg, zero_mul]
      rw [Finset.sum_mul] at h3
      simp only [h1] at h3
      rw [Finset.sum_comm] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => Algebra.smul_def _ _
    have h3 := hFieldIdentity_2 _ h2
    have hvImpl : Matrix.vecMul (fun a => g a * scale a) V⁻¹ = 0 := funext fun b => by
      simpa [Matrix.vecMul, dotProduct] using h3 b
    have h4 : Matrix.vecMul (Matrix.vecMul (fun a => g a * scale a) V⁻¹) V = Matrix.vecMul 0 V := by
      rw [hvImpl]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetImpl),
      Matrix.vecMul_one,
      Matrix.zero_vecMul] at h4
    exact (mul_eq_zero.mp (congrFun h4 a)).resolve_right (evalEqNatDegree a)
  let eqv : Fin (functionFieldGenus F K) ≃ 𝓑.CardCarrier := (finCongr hToNatIdentity).trans (Fintype.equivFin _).symm
  obtain ⟨e, subgroupInProof_8, he, hMvPolynomialEqZero, hdegImpl, hprim⟩ := hspanFinrank_4 F K hK existsSubalgebraIsAlgebraic s htrImpl hs0 hSmulEqBy hMulIdentity_483 (σ' ∘ eqv)
    (hLinearIndependentEqBy_9.comp _ eqv.injective) (fun a => hScaleIdentity (eqv a))
  refine ⟨subgroupInProof_8, existsSubalgebraIsAlgebraic, _, e, eqv, he, hMvPolynomialEqZero, hdegImpl, hprim, fun i hi => ?_⟩
  obtain ⟨spanIdentity_17, hSpanIdentity_18⟩ := hInsertRange_2 i hi
  obtain ⟨explicitBounds_10, submoduleZMod_60⟩ := hInsertRange_3 i hi
  have hD0 : valueImpl (x i) (𝓑.D existsSubalgebraIsAlgebraic) ≠ 0 := by
    rw [submoduleZMod_60]
    exact mul_ne_zero (hgood i hi).2 (hgood i hi).1
  have hHsMem_3 : (𝓑.D existsSubalgebraIsAlgebraic)⁻¹ ∈ (x i).1 := hInjectiveEqMvPolynomial i _ hD0
  have hValueIdentityIdentity := valueIdentity_8 (incInProof i) explicitBounds_10 hHsMem_3 hD0
  have supportedInProof : ∀ a, σ' a ∈ (x i).1 ∧ valueImpl (x i) (σ' a) =
      z.val (valuationIdentity_5 P j o a₀ a₁ i₀) / z.val (valuationIdentity_5 P j o a₀ a₁ i) * z.val (matrixIdentity_3 P j o a₀ a i) := by
    intro a
    have e1 : σ' a = algebraMap F K (scale a) * l a * (𝓑.D existsSubalgebraIsAlgebraic)⁻¹ := div_eq_mul_inv _ _
    have m := mul_mem (hAlgebraMapIdentity_205 i (scale a)) (hl a i).1
    rw [e1]
    refine ⟨mul_mem m hHsMem_3, ?_⟩
    rw [valueIdentity_9 (incInProof i) m hHsMem_3, valueIdentity_9 (incInProof i) (hAlgebraMapIdentity_205 i _) (hl a i).1, hφc, hValueIdentityIdentity, submoduleZMod_60,
      (hl a i).2, (logHeightLeNum a i (hgood i hi).1).2, hsMem_2]
    have := hsMem a
    have := hsMem a₀
    have := (hgood i hi).1
    have := (hgood i hi).2
    field_simp
  have hpowImpl : ∀ m : ℕ, (e : K) ^ m ∈ (x i).1 ∧ valueImpl (x i) ((e : K) ^ m) = (e : F) ^ m := by
    intro m
    have h : (e : K) ^ m = algebraMap F K ((e : F) ^ m) := by simp
    rw [h]
    exact ⟨hAlgebraMapIdentity_205 i _, hφc i _⟩
  have hysImpl := valueIdentity_23 (incInProof i) Finset.univ
    (fun a : Fin (functionFieldGenus F K) => (σ' ∘ eqv) a * (e : K) ^ a.val)
    (fun a _ => mul_mem (supportedInProof (eqv a)).1 (hpowImpl a.val).1)
  have hmainImpl := evalEvalEqZero_2 (incInProof i) (hφc i) subgroupInProof_8 spanIdentity_17 hysImpl.1 hMvPolynomialEqZero.root
  rw [hSpanIdentity_18, hysImpl.2] at hmainImpl
  convert hmainImpl using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply, valueIdentity_9 (incInProof i) (supportedInProof (eqv a)).1 (hpowImpl a.val).1, (hpowImpl a.val).2,
    (supportedInProof (eqv a)).2, mul_comm]

theorem liftCondition_159 : LiftCondition_73 := by
  intro hVMemL flatAlgebraMap hspanFinrank_4 G G' hL F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hK hsmImpl _ hcard hplImpl hz hdetImpl
    hsMem hgood
  classical
  obtain ⟨-, -, -, hgen, -⟩ := flatAlgebraMap F K 𝓑
  have hgIImpl : functionFieldGenus F K = Fintype.card 𝓑.CardCarrier := hgen hsmImpl
  let good : Finset M := Finset.univ.filter fun i => i ∉ insert o (Set.range j)
  have hHspanFinrankEqBy : 2 * hspanFinrank (functionFieldGenus F K) ^ 2 + 1 ≤ good.card := by
    have h1 : (insert o (Finset.univ.map j)).card ≤ Fintype.card 𝓑.CardCarrier + 1 :=
      (Finset.card_insert_le _ _).trans (by rw [Finset.card_map, Finset.card_univ])
    have h2 : Finset.univ \ insert o (Finset.univ.map j) ⊆ good := fun i hi => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        not_or, not_exists] at hi
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_range, not_or, not_exists]
      exact ⟨hi.1, fun x hx => hi.2 x (by simpa using hx)⟩
    have h3 := Finset.card_le_card_sdiff_add_card (s := (Finset.univ : Finset M))
      (t := insert o (Finset.univ.map j))
    have h4 := Finset.card_le_card h2
    rw [Finset.card_univ] at h3
    generalize hspanFinrank (functionFieldGenus F K) ^ 2 = r at *
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < good.card)
  have hgd : ∀ {i}, i ∈ good → i ∉ insert o (Set.range j) := fun hi => (Finset.mem_filter.mp hi).2
  have hi₀' := hgd hi₀
  obtain ⟨subgroupInProof_8, existsSubalgebraIsAlgebraic, spanUniv_3, e, eqv, he, hM, hD, hP, aevalElim_16⟩ :=
    hspanFinrankEqZero hVMemL flatAlgebraMap hspanFinrank_4 𝓑 y H q M P j o a₀ a₁ x z i₀ hK hsmImpl hi₀' hplImpl hz hdetImpl hsMem
      (fun i hi => ⟨(hgood i hi).1, (hgood i hi).2.1⟩)
  have hconst := hspanFinrankBound hL (functionFieldGenus F K)
  generalize hn : hspanFinrank (functionFieldGenus F K) = n at he hD hHspanFinrankEqBy hconst ⊢
  obtain ⟨pt⟩ : Nonempty (Fin (2 * n ^ 2 + 1) ↪ good) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hHspanFinrankEqBy)
  let p : Fin (2 * n ^ 2 + 1) → F × F := fun m =>
    (z.val (matrixIdentity_3 P j o a₀ a₁ (pt m)), ∑ a : Fin (functionFieldGenus F K), (e : F) ^ (a : ℕ) *
      (z.val (valuationIdentity_5 P j o a₀ a₁ i₀) / z.val (valuationIdentity_5 P j o a₀ a₁ (pt m)) *
        z.val (matrixIdentity_3 P j o a₀ (eqv a) (pt m))))
  have hB : 0 ≤ B := (valueNonneg_18 _).trans ((hgood i₀ hi₀').2.2.1 a₀)
  have hInjectiveEqEquivFin : Function.Injective (Prod.fst ∘ p) := by
    intro m m' hmm
    by_contra hNeInProof
    have hne' : (pt m : M) ≠ pt m' := fun h => hNeInProof (pt.injective (Subtype.ext h))
    exact ((hgood _ (hgd (pt m).2)).2.2.2 _ (hgd (pt m').2)).1 hne' hmm
  obtain ⟨submoduleMatrix_23, hboundInProof⟩ : ∃ submoduleMatrix_23 : ℕ, submoduleMatrix_23 = functionFieldGenus F K ^ 2 * n + 2 * functionFieldGenus F K + 1 := ⟨_, rfl⟩
  have h1 : (1 : ℝ) ≤ submoduleMatrix_23 := by
    rw [hboundInProof]
    exact_mod_cast Nat.le_add_left 1 _
  have hh : ∀ m, ht (p m).1 ≤ submoduleMatrix_23 * (1 + B) ∧ ht (p m).2 ≤ submoduleMatrix_23 * (1 + B) := by
    intro m
    have hi := hgd (pt m).2
    have hy := sumLePow_11 (functionFieldGenus F K) n e he B hB
      (z.val (valuationIdentity_5 P j o a₀ a₁ i₀) / z.val (valuationIdentity_5 P j o a₀ a₁ (pt m)))
      (fun a => z.val (matrixIdentity_3 P j o a₀ (eqv a) (pt m))) ((hgood i₀ hi₀').2.2.2 _ hi).2
      (fun a => (hgood _ hi).2.2.1 _)
    rw [← hboundInProof] at hy
    refine ⟨?_, hy⟩
    calc ht (p m).1 ≤ B := (hgood _ hi).2.2.1 a₁
      _ ≤ submoduleMatrix_23 * (1 + B) := by nlinarith
  obtain ⟨c, N, hc0, hN, hFinrankIdentity⟩ := cNeHeight subgroupInProof_8 existsSubalgebraIsAlgebraic spanUniv_3 n hM hP hD p hInjectiveEqEquivFin
    (fun m => aevalElim_16 _ (hgd (pt m).2)) (submoduleMatrix_23 * (1 + B)) (by positivity) hh
  refine ⟨C (C c) * subgroupInProof_8, existsSubalgebraIsAlgebraic, spanUniv_3, InjectiveConstrOfLinearIndependentTheory.natDegreeNatDegreeCMul hM hc0,
    InjectiveConstrOfLinearIndependentTheory.degreeLe_5 hD c, ?_⟩
  have hconst' : ((N * N ^ N * (N * (2 * n * submoduleMatrix_23) + 1) : ℕ) : ℝ) ≤ G' (functionFieldGenus F K) := by
    rw [hboundInProof]
    exact_mod_cast hconst N hN
  have hdiff : ((N * N ^ N * (N * (2 * n * submoduleMatrix_23) + 1) : ℕ) : ℝ) * (1 + B) -
      N * ((N : ℝ) ^ N * (N * (2 * n * (submoduleMatrix_23 * (1 + B))) + 1)) = N * (N : ℝ) ^ N * B := by
    push_cast
    ring
  have hpos : 0 ≤ (N : ℝ) * (N : ℝ) ^ N * B := by positivity
  calc height (C (C c) * subgroupInProof_8) ≤ N * ((N : ℝ) ^ N * (N * (2 * n * (submoduleMatrix_23 * (1 + B))) + 1)) := hFinrankIdentity
    _ ≤ ((N * N ^ N * (N * (2 * n * submoduleMatrix_23) + 1) : ℕ) : ℝ) * (1 + B) := by linarith
    _ ≤ G' (functionFieldGenus F K) * (1 + B) := by gcongr

end Corollaries.Curves
