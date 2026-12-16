import P.MumfordTateHeights.ThetaValueBounds.Approx
import P.MumfordTateHeights.ThetaValueBounds.MatrixIdentityPderivGt

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open OptimalSubvarieties.ThetaGaloisOrbits (closedBallMembership IsSymmSubCondition sInfAlg rtImpl ht MvPolynomialAevalCondition submoduleField)
open ThetaFunctions (subalgebraEnd_2 isAlgebraicIff)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem cardNonneg_7 (h0 : submoduleField) {κ : Type} [Fintype κ] {k : ThetaGaloisOrbits.snocLast} [NumberField k] {x : κ → ℂ} (ne : x ≠ 0) {y : κ × κ → k}
    (hy : ∀ i, (y i : ℂ) = rtImpl x i) : 0 ≤ ht y ∧ sInfAlg (rtImpl x) ≤ 2 * Fintype.card (κ × κ) * ht y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  refine ⟨(Real.sInf_nonneg fun t h => ((h0.1 _ x).1 t h).2).trans ((h0.1 _ x).2.2.2 k y ne hy).1,
    ((h0.1 _ (rtImpl x)).2.2.2 k (fun p => y p.1 / y p.2) (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩) fun p => by
      rw [IntermediateField.coe_div, hy, hy]; rfl).1.trans ?_⟩
  rw [ht, ht, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum (g := fun p => Height.logHeight₁ (y p.1) + Height.logHeight₁ (y p.2))
    fun p _ => ?_).trans_eq ?_) (Nat.cast_nonneg _)
  · rw [div_eq_mul_inv, ← Height.logHeight₁_inv (y p.2)]
    exact Height.logHeight₁_mul_le _ _
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring

theorem finrankLeArithmeticAction_2 (h0 : submoduleField) (h1 : PolynomialMonicCondition) {M : ℕ} {𝒯} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) : ∃ a : ℕ, ∀ (T : Pt (g + r)) (k : ThetaGaloisOrbits.snocLast) [NumberField k]
    y (γ : submoduleAddSubmonoid (g + r)) (X : ℕ), MvPolynomialAevalCondition M T k y → baseVarInProof γ → arithmeticActionImpl γ.1 T ∈ detEqUniv g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', FiniteDimensionalMvPolynomial M (arithmeticActionImpl γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨e, e0, finsuppAntidiagIffDegree⟩ := submoduleInProof_8.mono
  refine ⟨e + 2 * Fintype.card (elimAddCases g r M × elimAddCases g r M), fun T k _ y γ X ⟨hT, aevalIdentity_14, hy⟩ hγ hT' hX => ?_⟩
  obtain ⟨π, ζ, z1Impl, -, finsuppAntidiagIffDegree⟩ := finsuppAntidiagIffDegree γ hγ
  obtain ⟨s, -, finsuppAntidiagIffDegree⟩ := finsuppAntidiagIffDegree T hT
  replace finsuppAntidiagIffDegree : ∀ i, ∃ j, co M (arithmeticActionImpl γ.1 T) i = s * ζ j * co M T j := fun i =>
    ⟨(i.1, (π i.1).symm i.2), by rw [← finsuppAntidiagIffDegree, Equiv.apply_symm_apply]⟩
  choose ρ finsuppAntidiagIffDegree using finsuppAntidiagIffDegree
  obtain ⟨c, hc⟩ := (submoduleInProof_8.off _ hT').2 none
  have n1 := mul_ne_zero_iff.1 (finsuppAntidiagIffDegree _ ▸ hc)
  have ne : co M T ≠ 0 := Function.ne_iff.2 ⟨_, n1.2⟩
  have q : ∀ i j, co M (arithmeticActionImpl γ.1 T) i / co M (arithmeticActionImpl γ.1 T) j = ζ (ρ i) / ζ (ρ j) * rtImpl (co M T) (ρ i, ρ j) := fun i j => by
    rw [finsuppAntidiagIffDegree, finsuppAntidiagIffDegree, mul_assoc, mul_assoc, mul_div_mul_left _ _ (left_ne_zero_of_mul n1.1), mul_div_mul_comm, rtImpl]
  obtain ⟨k', _, le, hz, d⟩ := finiteDimensionalLeFinrank_3 k e0
  have : NeZero e := ⟨e0.ne'⟩
  have zzImpl : ∀ j, ζ j ∈ k' := fun j => by
    obtain ⟨i, -, h⟩ := (isPrimitiveRoot e0).eq_pow_of_pow_eq_one (z1Impl j)
    exact h ▸ pow_mem hz i
  have rk : SubmoduleMatrixCondition k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨y0Impl, b⟩ := cardNonneg_7 h0 ne hy
  have b2Impl := ((h1.1 _ _ (rtImpl (co M (arithmeticActionImpl γ.1 T))) _ 0 (mBound_3 fun p => ⟨_, e, _, e0.ne', by
    rw [div_pow, z1Impl, z1Impl, div_one], q p.1 p.2⟩)).2 (algInProof_2 h0 rk ne) (Function.ne_iff.2 ⟨((none, c), (none, c)),
      div_ne_zero hc hc⟩)).2
  replace d : (Module.finrank ℚ k' : ℝ) ≤ e * Module.finrank ℚ k := by exact_mod_cast d
  refine ⟨y0Impl, k', hT', inferInstance, le aevalIdentity_14, fun i j => q i j ▸ mul_mem (div_mem (zzImpl _) (zzImpl _)) (le (rk _ _)), ?_⟩
  push_cast at b2Impl ⊢
  have p1 := Nat.cast_nonneg (α := ℝ) e
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (elimAddCases g r M × elimAddCases g r M))
  have p3Impl := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  clear * - p1 p2 p3Impl b b2Impl d y0Impl hX
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hX p1, mul_le_mul_of_nonneg_left hX p2, mul_nonneg p1 y0Impl,
    mul_nonneg p2 y0Impl, mul_nonneg p1 p3Impl, mul_nonneg p2 p3Impl]

theorem cardOneApply {p q : OptimalSubvarieties.subringInProof_9 g r ℝ} {a b : ℝ} (hp : ∀ i j, |p i j| ≤ a) (hq : ∀ i j, |q i j| ≤ b) (i j : Fin r) :
    |(pᵀ * J (Fin g) ℝ * q) i j| ≤ Fintype.card (idealMvPowerSeries_2 g) ^ 2 * (a * b) :=
  (cardAbsSumLeSumAbs_2 (f := (pᵀ * J (Fin g) ℝ) i) (fun l => cardAbsSumLeSumAbs_2 (f := pᵀ i) (g := fun m => J (Fin g) ℝ m l) (b := 1)
    (fun m => hp m i) fun m => by
      rcases l with l | l <;> rcases m with m | m <;> simp [J, one_apply] <;> split_ifs <;> simp)
    fun l => hq l j).trans_eq (by ring)

theorem cardBound_164 {c : ℝ} {T : Pt (g + r)} (h : MorGtSubmoduleCondition c T) {q p : ℕ} (q0 : 0 < q) {v : OptimalSubvarieties.subringInProof_9 g r ℤ} (hvImpl : ∀ i j, |v i j| ≤ p)
    (i j : Fin r) : |(intermediateFieldBound T (algebraMapIdentity_5 q v) i j).re| ≤ (1 + Fintype.card (idealMvPowerSeries_2 g) ^ 2 * p : ℕ) := by
  have b : ∀ i j, |matrixInProof_4 (algebraMapIdentity_5 q v) i j| ≤ p := fun i j => by
    rw [show matrixInProof_4 (algebraMapIdentity_5 q v) i j = (q : ℝ)⁻¹ * v i j by simp [matrixInProof_4, algebraMapIdentity_5], abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast q0))).trans
      (by exact_mod_cast hvImpl i j)
  have a1 := abs_le.1 (cardOneApply b h.2.2.1 i j)
  have a2 := abs_le.1 (cardOneApply h.2.2.1 b i j)
  have a3 := abs_le.1 (h.2.2.2 i j)
  rw [show (intermediateFieldBound T (algebraMapIdentity_5 q v) i j).re = (ssImpl T i j).re + 2⁻¹ * (((morGt T)ᵀ * J (Fin g) ℝ * matrixInProof_4 (algebraMapIdentity_5 q v)) i j -
    ((matrixInProof_4 (algebraMapIdentity_5 q v))ᵀ * J (Fin g) ℝ * morGt T) i j) from rfl, abs_le]
  push_cast
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem submoduleSpanMono_3 {U : Submodule ℚ (matrixSymplecticGroup g ℚ)} {X : ℝ} {Y : ℕ} (h : ThetaFunctions.MatrixDerivationCondition (U : Set (matrixSymplecticGroup g ℚ)) X) (le : X ≤ Y) : SubmoduleSpanCondition U Y :=
  fun _ hx => Submodule.span_mono (fun _ h => And.intro h.1 (h.2.imp fun _ h =>
    And.intro (fun i j => by exact_mod_cast (h.2 i j).trans le) h.1.symm)) (h hx)

theorem symplecticGroupSymplecticDet_2 (x : Ext) {γ : submoduleAddSubmonoid (g + r)} (hγ : baseVarInProof γ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {N : ℕ}
    (h : SubmoduleSpanCondition (closedBallMembership ⊥ (arithmeticActionImpl γ.1 T)).toSubmodule N) : TotalDegreeCondition (closedBallMembership ⊥ T) N := by
  obtain ⟨f, -, -, ⟨-, prodEqMul, -, -, sizeInProof, modelInProof_3, -⟩, -⟩ := x
  have natDegreeEqEval := ((prodEqMul g r).2.2.1 γ hγ).1
  have u := SymplecticGroup.symplectic_det natDegreeEqEval.1
  have c := normalizerInProof_2 sizeInProof modelInProof_3 natDegreeEqEval ((modelInProof_3 g r _ natDegreeEqEval).2.2.1 ⊥ T hT)
  rw [← (f.hL2 _).1] at c
  refine ((modelInProof_3 g r _ (modelInProof_3 g r _ natDegreeEqEval).1).2.2.2 (closedBallMembership ⊥ (arithmeticActionImpl γ.1 T)) _ fun A => ?_).1 γ⁻¹ (inv_eq_left_inv (by
    rw [← MumfordTateBounds.T.mulIdentity_12, ← Submonoid.coe_mul, inv_mul_cancel]; exact MumfordTateBounds.T.oneIdentity_5)) N ⟨1, fun j => one_mulVec _,
      h.trans (Submodule.span_mono fun A h => And.intro h.1 (h.2.imp fun B h => And.intro h.1 ?_))⟩
  · refine Iff.trans ?_ (c _).symm
    simp only [nonsing_inv_nonsing_inv _ u, mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    rfl
  · rw [inv_one, show derivationInProof (1 : submoduleAddSubmonoid (g + r)).1 = 1 from MumfordTateBounds.T.oneIdentity_5, one_mul, mul_one]
    exact h.2

theorem betaTriMem_2 : ExtSubmoduleFieldCondition_6 := by
  intro x h0 h1 betaInProof_2 beta c2 existsUnivFilter triMem betaInProof_3 mvPolynomialEqDet g
  have f := x.fr
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, -, sizeInProof, modelInProof_3, -⟩ := x.matrixIdentity_5
  obtain ⟨c, c0, red⟩ := f.frameInProof_46 g
  refine impInProof (dvdMulRightDvdMulLeftGt (dvdMulRightDvdMulLeftGt (mvPolynomialEqDet g c c0) (beta g)) (x.b.2.2.2.1 g)) ?_
  rintro M - ⟨⟨mvPolynomialEqDet, beta⟩, c', 𝒯, valuationLtOne⟩ r
  obtain ⟨a, pr⟩ := finrankLeArithmeticAction_2 h0 h1 (x.b.2.2.2.2.1 g r M c' 𝒯 valuationLtOne)
  obtain ⟨e₁, mvPolynomialEqDet⟩ := mvPolynomialEqDet r
  obtain ⟨e₂, c2⟩ := c2 g r
  obtain ⟨e₃, beta⟩ := beta r
  obtain ⟨e₄, betaInProof_2⟩ := betaInProof_2 (r * r)
  obtain ⟨e₅, betaInProof_3⟩ := betaInProof_3 g r
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, hZImpl⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (idealMvPowerSeries_2 g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ := HFCondition.isNonarchimedeanIff (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW hZImpl hY hp; fun_prop)
  refine ⟨e, fun T k _ y hy => ?_⟩
  obtain ⟨γ, hγ, hr⟩ := (maxLeMaxRightMap g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨y0Impl, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, symplecticGroupSymplecticDet_2 x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr y0Impl valuationLtOne red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize arithmeticActionImpl γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace hZImpl := congrFun hZImpl X
  replace hW := congrFun hW X
  beta_reduce at hp hY hZImpl hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, b1Impl, b2Impl, b3Impl, mU⟩ := mvPolynomialEqDet T' k' X hr hk
  clear mvPolynomialEqDet
  rw [← hp] at b1Impl b3Impl
  replace b2Impl : ∀ i j, |v₀ i j| ≤ p := fun i j => (b2Impl i j).trans_eq (by exact_mod_cast hp.symm)
  have pV : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p b3Impl
  obtain ⟨n, n0, normIff, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (wordInProof b3Impl (by omega))
    (starIdentity_10 f.frameInProof_5 hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, addSubmonoidInProof_2, hK⟩ := finiteDimensionalLeFinrank_5 k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * intermediateFieldBound T' (algebraMapIdentity_5 q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := betaInProof_2 K Z _ (Nat.cast_le.2 (addSubmonoidInProof_2.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta betaInProof_2 hK addSubmonoidInProof_2
  obtain ⟨q', s₀, L, q1Impl, d1, d2, d3, matrixInProof_89⟩ := c2 (intermediateFieldBound T' (algebraMapIdentity_5 q v₀)) W n n0 (by omega) (((maxLeMaxRightMap g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (cardBound_164 hr q0 b2Impl i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := triMem g r _ 𝔩 U L hl ⟨((f.frameInProof_5 g).2.2.2.2 _ hr.2.1.1).1.2.1, matrixInProof_89.2.1, mU.1, matrixInProof_89.2.2.1⟩
  obtain ⟨𝔢, hSubmoduleSubalgebraEnd⟩ : ∃ 𝔢 : Submodule ℚ (matrixSymplecticGroup g ℚ), (𝔢 : Set (matrixSymplecticGroup g ℚ)) = subalgebraEnd_2 (-ofRealIdentity (rankLeMinpoly T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (mulEqDiagonal (SiegelModularVarieties.subDep (rankLeMinpoly T')))), Set.ext fun a => (subalgebraEndIffSubDep f hr.2.1.1 a).symm⟩
  rw [← hSubmoduleSubalgebraEnd] at A2 s2
  refine betaInProof_3 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (submoduleSpanMono_3 s1' pV) (submoduleSpanMono_3 s2 pV) (wordInProof b3Impl (by omega))
    (wordInProof d3 (by omega)) q0 (by omega) q1Impl (by omega) (fun i j => (b2Impl i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [algebraMapIdentity_5, q1Impl.ne'] using matrixInProof_89.1.apply i j
  · rw [closedBallMembership, lieEqSubDep m1]
    exact (normalizerInProof_2 sizeInProof modelInProof_3 (mulMembership_14 prodEqMul _ matrixInProof_89.1) (existsUnivFilter g r T' hr.1 _ U _ L mU matrixInProof_89) A).trans (A2 _)

end OptimalSubvarieties.ThetaValueBounds
