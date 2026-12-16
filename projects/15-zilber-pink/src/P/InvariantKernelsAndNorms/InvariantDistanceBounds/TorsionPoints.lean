import P.InvariantKernelsAndNorms.RootOfUnityAverages.TorsionPoints
import P.InvariantKernelsAndNorms.RootOfUnityAverages.ApplyNonnegMapSubLeAdd
import P.InvariantKernelsAndNorms.RootOfUnityAverages.PosSemidefPosDef

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.DistMidpointLeftDistMidpointRightTheory
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open MeasureTheory Metric

theorem valuationLtOne_3 {a T : ℝ} {j : ℕ} (a0 : 0 ≤ a) (h : a ≤ T.exp) (l : j ≤ T) : a ^ j ≤ (T ^ 2).exp := by
  refine (pow_le_pow_left₀ a0 h j).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, sq]
  exact mul_le_mul_of_nonneg_right l ((Nat.cast_nonneg j).trans l)

theorem dNotMemAdjoin {R n c P : ℕ} {A A₁ : ℝ} (r : 8192 ≤ R) (l : n ≤ R) (l' : c ≤ R) (ePImpl : P = (c + 1) * n)
    (eA : A = 2 ^ n * (4 * c * 4 ^ c + 1) ^ n) (hPowIdentity_107 : A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial) :
    (1 + 2 * (A * A₁)) * Real.exp c ≤ PureShimuraBounds.submoduleInProof_47.X 2 R ∧ ((4 * (P + 1) + 2 : ℕ) : ℝ) ≤ PureShimuraBounds.submoduleInProof_47.X 2 R := by
  have r' : (8192 : ℝ) ≤ R := by exact_mod_cast r
  have n1 : (n : ℝ) ≤ R := Nat.cast_le.2 l
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 l'
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * R ^ 2 := ⟨_, rfl⟩
  have t1 : 16 * (R : ℝ) ≤ T := by nlinarith
  have m1 : ((P + 1 : ℕ) : ℝ) ≤ T := by
    rw [ePImpl]; push_cast; nlinarith [mul_le_mul c1 n1 n0 (c0.trans c1)]
  have ex : ∀ {a T : ℝ}, a ≤ T → a ≤ T.exp := fun {a T} h => by linarith [Real.add_one_le_exp T]
  have t2 : T ≤ T ^ 2 := by nlinarith
  have t3Impl : 7 * T ^ 2 ≤ Real.exp R := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp R (by linarith) 5)
    rw [hT, le_div_iff₀ (by positivity), show ((Nat.factorial 5 : ℕ) : ℝ) = 120 by norm_num [Nat.factorial]]
    nlinarith [mul_le_mul_of_nonneg_right r' (show 0 ≤ (R : ℝ) ^ 4 by positivity), show 0 ≤ (R : ℝ) ^ 4 by positivity]
  refine ⟨?_, ex (le_trans (by push_cast at m1 ⊢; linarith) t3Impl)⟩
  have u1 := valuationLtOne_3 (a := 2) (j := n) (T := T) (by norm_num) (ex (by linarith)) (by linarith)
  have primrecGtUnpair := valuationLtOne_3 (a := 4 * c * 4 ^ c + 1) (j := n) (T := T) (by positivity) (by
    have a : (4 : ℝ) ^ c ≤ Real.exp (c * 4) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (ex le_rfl) c
    have d : (1 : ℝ) ≤ 4 ^ c := one_le_pow₀ (by norm_num)
    calc _ ≤ (4 * (c : ℝ) + 1) * 4 ^ c := by rw [add_mul, one_mul]; linarith
      _ ≤ Real.exp (4 * c) * Real.exp (c * 4) :=
        mul_le_mul (Real.add_one_le_exp _) a (by positivity) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith) (by linarith)
  have wittVector := valuationLtOne_3 (a := 3) (j := P) (T := T) (by norm_num) (ex (by linarith)) (by push_cast at m1; linarith)
  have u4 := valuationLtOne_3 (a := 8 * c) (j := P + 1) (T := T) (by positivity) (ex (by linarith)) m1
  have hNLeT_2 : ((P + 1).factorial : ℝ) ≤ (T ^ 2).exp := le_trans (by exact_mod_cast Nat.factorial_le_pow (P + 1))
    (valuationLtOne_3 (a := (P + 1 : ℕ)) (j := P + 1) (by positivity) (ex m1) m1)
  have hSupportEqSumLeCardNsmul : Real.exp c ≤ (T ^ 2).exp := Real.exp_le_exp.2 (by linarith)
  have hAddEqProd : 3 ≤ (T ^ 2).exp := ex (by linarith)
  have hIsUnitEqFrame : (T ^ 2).exp ^ 7 ≤ PureShimuraBounds.submoduleInProof_47.X 2 R := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by exact_mod_cast t3Impl)
  generalize (T ^ 2).exp = U at u1 primrecGtUnpair wittVector u4 hNLeT_2 hSupportEqSumLeCardNsmul hAddEqProd hIsUnitEqFrame
  have u0 : 0 ≤ U := by linarith
  have hEquivIdentity_8 : 1 ≤ U ^ 5 := one_le_pow₀ (by linarith)
  calc _ ≤ (U ^ 5 + 2 * (U * U * (U * U * U))) * U := by rw [eA, hPowIdentity_107]; gcongr
    _ = 3 * U ^ 6 := by ring
    _ ≤ U * U ^ 6 := by gcongr
    _ ≤ _ := by rw [← pow_succ']; exact hIsUnitEqFrame

theorem oneLePow_22 (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial ∧
    ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, rfl, fun k hk X hX => ?_⟩
  set N := k / 2
  have hMatrixBound_9 : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hValueEqZero_15 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := factorialLePow_9 N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have hm2Impl : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have integerInProof_15 : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have hm2Impl : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have hkeyImpl : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have hTotalDegreeLePow : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have hlowImpl : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have hClosedBallMembership : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

section
variable (D : Dt)
def SubmoduleTorsionPointsCarrier : Type := {c : ℕ // 0 < c ∧ PureShimuraBounds.submoduleInProof_47.ArithmeticSubmoduleMatrixCarrier c D}
def torsionPoints_29 (torsionPoints_5 : SubmoduleTorsionPointsCarrier D) : ℕ := torsionPoints_5.1

theorem torsionPointsPos_2 (torsionPoints_5 : SubmoduleTorsionPointsCarrier D) : 0 < torsionPoints_29 D torsionPoints_5 := torsionPoints_5.2.1

theorem matrixZModPos (torsionPoints_5 : SubmoduleTorsionPointsCarrier D) {x y : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < matrixZMod D x y :=
  (torsionPoints_5.2.2 x hx y hy).1

theorem matrixZModLeOne_2 (torsionPoints_5 : SubmoduleTorsionPointsCarrier D) {x y : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    matrixZMod D x y * (1 + derivLogDeriv D y x / torsionPoints_29 D torsionPoints_5) ≤ 1 :=
  (torsionPoints_5.2.2 x hx y hy).2.1

theorem oneLeMatrixZMod_2 (torsionPoints_5 : SubmoduleTorsionPointsCarrier D) {x y : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ matrixZMod D x y * (1 + derivLogDeriv D y x) ^ torsionPoints_29 D torsionPoints_5 :=
  (torsionPoints_5.2.2 x hx y hy).2.2.1

theorem torsionPointsBound_2 (torsionPoints_5 : SubmoduleTorsionPointsCarrier D) {x y : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) :
    instValuationSubringMax D x v ≤ (1 + √(derivLogDeriv D y x)) ^ torsionPoints_29 D torsionPoints_5 * instValuationSubringMax D y v :=
  (torsionPoints_5.2.2 x hx y hy).2.2.2.1 v

theorem torsionPointsBound {ν : Measure (submoduleInProof_4 D.n)} (hH : SubgroupCondition_3 D ν) (hMulDistinct_2 : ModelClosedConditionCondition) (errInProof_16 : IsHomogeneousAevalCondition) (torsionPoints_5 : SubmoduleTorsionPointsCarrier D) (sepInProof_2 : PosDefCardCondition)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | sepInProof D g ≤ s} ≤ (⌊(2 * √s / √(r / (torsionPoints_29 D torsionPoints_5 * 2 ^ torsionPoints_29 D torsionPoints_5 *
      (1 + √s) ^ torsionPoints_29 D torsionPoints_5)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | sepInProof D g ≤ r} := by
  set c := torsionPoints_29 D torsionPoints_5 with hCEqAdd
  have hc : 0 < c := torsionPointsPos_2 D torsionPoints_5
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with hAddIdentity_8
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.summableGtExp D.y₀).PosDef := D.mem.2
  have hy0 := memConnectedComponentInMemMem_2 D
  have hnq := valueNonneg_212 D D.mem
  have hMatrixIdentity_106 : ∀ v, instValuationSubringMax D D.y₀ (-v) = instValuationSubringMax D D.y₀ v := by intro v; simp [instValuationSubringMax, Matrix.mulVec_neg]
  let O : Set (MatrixMvPolynomialCondition D.n ℝ) := {x | (∃ h ∈ subgroupInProof_4 D, x = h *ᵥ D.y₀) ∧ instValuationSubringMax D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (MatrixMvPolynomialCondition D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ instValuationSubringMax D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := sepInProof_2 D.n ((δ ^ 2)⁻¹ • D.summableGtExp D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v hvImpl
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hvImpl
      refine ⟨?_, ?_⟩
      · have h1 : instValuationSubringMax D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have hNeInProof : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem hNeInProof hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have valuationAlgebraMap_5 : ∀ x ∈ O, ∃ x' ∈ F, instValuationSubringMax D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [instValuationSubringMax] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' hNeInProof
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) hNeInProof
        · rw [h]; exact hcon z' h'
        · rw [h', ← hMatrixIdentity_106, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' hNeInProof
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have isHomogeneousInProof_97 : ∀ x' ∈ F, ∃ h ∈ subgroupInProof_4 D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh hFInProof_3 hhx using isHomogeneousInProof_97
  have hsub : {g : submoduleInProof_4 D.n | sepInProof D g ≤ s} ⊆ (subgroupInProof_4 D : Set (submoduleInProof_4 D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : submoduleInProof_4 D.n | sepInProof D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases hDerivativeIdentity_2 : g ∈ (subgroupInProof_4 D : Set (submoduleInProof_4 D.n))
    · right
      set x := of g *ᵥ D.y₀ with hxdef
      have hxO : x ∈ O := ⟨⟨of g, hDerivativeIdentity_2, rfl⟩, hg⟩
      obtain ⟨x', hValueIdentity_2, hlt⟩ := valuationAlgebraMap_5 x hxO
      refine Set.mem_iUnion₂.2 ⟨x', hValueIdentity_2, ?_⟩
      set h := hh x' with isLocalInProof
      have hSubgroupIdentity_8 : h ∈ subgroupInProof_4 D := hFInProof_3 x' hValueIdentity_2
      have hWittVectorIdentity_4 : x' = h *ᵥ D.y₀ := hhx x' hValueIdentity_2
      have hSep_2 := connectedComponentInSubset D hSubgroupIdentity_8
      have hSubgroupIdentity_7 : h⁻¹ ∈ subgroupInProof_4 D := ((errInProof_16 D).2.2.1 h hSubgroupIdentity_8).2.1
      have hSep := connectedComponentInSubset D hSubgroupIdentity_7
      have hAddLeX : x ∈ D.X := (connectedComponentInSubset D hDerivativeIdentity_2).2 D.y₀ hy0
      have hpX : x' ∈ D.X := hWittVectorIdentity_4 ▸ hSep_2.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := hSep.2 x hAddLeX
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [hWittVectorIdentity_4, mulVec_mulVec, nonsing_inv_mul _ hSep_2.1.1, one_mulVec]
      show derivLogDeriv D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have algebraMapInProof_147 : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [algebraMapInProof_147]
      have ha : derivLogDeriv D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := torsionPointsBound_2 D torsionPoints_5 hpX hy0 (x - x')
        have hs' : derivLogDeriv D D.y₀ x' ≤ s := (hF.1 hValueIdentity_2).2
        calc derivLogDeriv D x' x = instValuationSubringMax D x' (x - x') := rfl
          _ ≤ (1 + √(derivLogDeriv D D.y₀ x')) ^ c * instValuationSubringMax D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have hzeroZMOD : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have ht0Impl : 0 ≤ derivLogDeriv D x' x := valueNonneg_212 D (xMemPts_3 D hpX) _
      have ht1Impl : derivLogDeriv D x' x ≤ r / (c * 2 ^ c) := ha.trans hzeroZMOD.le
      have hc2Impl : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have hCoeffEqAlgebraMap : derivLogDeriv D x' x ≤ 1 := ht1Impl.trans ((div_le_one (by linarith)).2 (hr1.trans hc2Impl))
      have hb1 := matrixZModLeOne_2 D torsionPoints_5 hix hy0
      rw [← hip, matrixZModIdentity_28 D hMulDistinct_2 (SupportMonomialDegCondition.ackBound hMulDistinct_2) hSep hAddLeX hpX] at hb1
      rw [hip] at hb1
      have hb2 := oneLeMatrixZMod_2 D torsionPoints_5 hAddLeX hpX
      have hb0Impl := matrixZModPos D torsionPoints_5 hAddLeX hpX
      have hle : 1 + derivLogDeriv D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + derivLogDeriv D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) hb0Impl
      have hbe := powBoundInProof_802 c ht0Impl hCoeffEqAlgebraMap
      have h2InProof_4 : (2 : ℝ) ^ c * derivLogDeriv D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * derivLogDeriv D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : derivLogDeriv D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact hDerivativeIdentity_2
  have hqm : Measurable (sepInProof D) := (continuousInProof_40 D).measurable
  have hU : ∀ x' ∈ F, ν {g : submoduleInProof_4 D.n | sepInProof D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | sepInProof D g ≤ r} := by
    intro x' hx'
    have hinv := ((errInProof_16 D).2.2.1 _ (hFInProof_3 x' hx')).2.1
    have hm : @Measure.map (submoduleInProof_4 D.n) (submoduleInProof_4 D.n) _ _ (fun g : submoduleInProof_4 D.n => ((hh x')⁻¹ * of g : FlipCondition D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (submoduleInProof_4 D.n) (submoduleInProof_4 D.n) _ _ fun g : submoduleInProof_4 D.n => ((hh x')⁻¹ * of g : FlipCondition D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := submoduleInProof_4 D.n))).measurable
    have hMatrixBound_2 : MeasurableSet {g : submoduleInProof_4 D.n | sepInProof D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : submoduleInProof_4 D.n | sepInProof D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (submoduleInProof_4 D.n) (submoduleInProof_4 D.n) _ _ (fun g : submoduleInProof_4 D.n => ((hh x')⁻¹ * of g : FlipCondition D.n ℝ)) ν)
          {g | sepInProof D g ≤ r} := (Measure.map_apply hL hMatrixBound_2).symm
      _ = ν {g | sepInProof D g ≤ r} := by rw [hm]
  have hG0Impl : ν (subgroupInProof_4 D : Set (submoduleInProof_4 D.n))ᶜ = 0 := hH.1
  calc ν {g | sepInProof D g ≤ s}
      ≤ ν ((subgroupInProof_4 D : Set (submoduleInProof_4 D.n))ᶜ ∪ ⋃ x' ∈ F, {g : submoduleInProof_4 D.n | sepInProof D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (subgroupInProof_4 D : Set (submoduleInProof_4 D.n))ᶜ + ν (⋃ x' ∈ F, {g : submoduleInProof_4 D.n | sepInProof D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : submoduleInProof_4 D.n | sepInProof D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq hG0Impl) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | sepInProof D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | sepInProof D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

theorem eNNRealNonneg {ν : Measure (submoduleInProof_4 D.n)} (hH : SubgroupCondition_3 D ν) (hMulDistinct_2 : ModelClosedConditionCondition) (errInProof_16 : IsHomogeneousAevalCondition) (torsionPoints_5 : SubmoduleTorsionPointsCarrier D) (sepInProof_2 : PosDefCardCondition) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, (A = 2 ^ D.n * (4 * torsionPoints_29 D torsionPoints_5 * 4 ^ torsionPoints_29 D torsionPoints_5 + 1) ^ D.n ∧
      P = (torsionPoints_29 D torsionPoints_5 + 1) * D.n) ∧ ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | sepInProof D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | sepInProof D g ≤ 1 / k} := by
  set c := torsionPoints_29 D torsionPoints_5
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast torsionPointsPos_2 D torsionPoints_5
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, ⟨rfl, rfl⟩, fun k hk s hs => ?_⟩
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact hValueEqZero_15
  refine (torsionPointsBound D hH hMulDistinct_2 errInProof_16 torsionPoints_5 sepInProof_2 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with hZImpl
  have hZ0 : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [hZImpl, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have aevalPderiv_5 : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have mulIdentity_8 : 0 ≤ k * s := by positivity
  have hPowEqBy_305 : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have hZ1 : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

theorem torsionPointsPos (torsionPoints_5 : SubmoduleTorsionPointsCarrier D) {g : submoduleInProof_4 D.n} (hg : g ∈ (subgroupInProof_4 D : Set (submoduleInProof_4 D.n))) :
    0 < cardEqT D (of g *ᵥ D.y₀) ∧ cardEqT D (of g *ᵥ D.y₀) * (1 + sepInProof D g / torsionPoints_29 D torsionPoints_5) ≤ 1 ∧
      1 ≤ cardEqT D (of g *ᵥ D.y₀) * (1 + sepInProof D g) ^ torsionPoints_29 D torsionPoints_5 ∧ 0 ≤ sepInProof D g := by
  have hy0 := memConnectedComponentInMemMem_2 D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (connectedComponentInSubset D hg).2 D.y₀ hy0
  have hr := matrixZModIdentity_26 D (xMemPts_3 D hx)
  refine ⟨?_, ?_, ?_, valueNonneg_212 D D.mem _⟩
  · rw [← hr]; exact matrixZModPos D torsionPoints_5 hx hy0
  · rw [← hr]; exact matrixZModLeOne_2 D torsionPoints_5 hx hy0
  · rw [← hr]; exact oneLeMatrixZMod_2 D torsionPoints_5 hx hy0

theorem eNNRealBound_28 {ν : Measure (submoduleInProof_4 D.n)} (hH : SubgroupCondition_3 D ν) (torsionPoints_5 : SubmoduleTorsionPointsCarrier D) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (hValueNonneg_35 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | sepInProof D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | sepInProof D g ≤ 1 / k})
    (hkeyImpl : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (torsionPoints_29 D torsionPoints_5 * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * sepInProof D g}, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | sepInProof D g ≤ 1 / k} := by
  set c := torsionPoints_29 D torsionPoints_5
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast torsionPointsPos_2 D torsionPoints_5
  have hk1Impl : 1 ≤ k := by omega
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
  have hk0Impl : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have kInProof : 0 < ρ := by positivity
  have hqm : Measurable (sepInProof D) := (continuousInProof_40 D).measurable
  set S : ℕ → Set (submoduleInProof_4 D.n) := fun j => {g | ρ * 2 ^ j ≤ sepInProof D g ∧ sepInProof D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | sepInProof D g ≤ 1 / k}
  have hsub : {g : submoduleInProof_4 D.n | R ≤ k * sepInProof D g} ⊆ ⋃ j, S j := by
    intro g hg
    have hBoundedDegreeIdentity_4 : ρ ≤ sepInProof D g := by
      rw [hρ, div_le_iff₀ hk0Impl, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (sepInProof D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, sepInProof D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ kInProof] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact hBoundedDegreeIdentity_4
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := gMemSubgroup D hH
  have htermImpl : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hClosedBallMembership : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have hSubIdentity_3 : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have hValuationIdentity_2 : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem hValuationIdentity_2, ae_restrict_of_ae hG] with g hgSImpl hDerivativeIdentity_2
      obtain ⟨h0, h1, -, hq0Impl⟩ := torsionPointsPos D torsionPoints_5 hDerivativeIdentity_2
      refine ENNReal.ofReal_le_ofReal ?_
      have hq1Impl : 1 ≤ 1 + sepInProof D g / c := le_add_of_nonneg_right (by positivity)
      have hle1 : cardEqT D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : cardEqT D (of g *ᵥ D.y₀) ≤ (1 + sepInProof D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(cardEqT D (of g *ᵥ D.y₀) ^ k) ≤ cardEqT D (of g *ᵥ D.y₀) ^ (k / 2) := powBoundInProof_874 h0.le hle1 k
        _ ≤ ((1 + sepInProof D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + sepInProof D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact hgSImpl.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | sepInProof D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact hValueNonneg_35 k hk1Impl _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have hZModEqLinearCombination : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [hZModEqLinearCombination]
          have hk' := hkeyImpl k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, hSubIdentity_3]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have hgeom : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * sepInProof D g}, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum htermImpl
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, hgeom]
end

theorem cardEqLinearMap (hMulDistinct_2 : ModelClosedConditionCondition) (errInProof_16 : IsHomogeneousAevalCondition) (sepInProof_2 : PosDefCardCondition) : PureShimuraBounds.submoduleInProof_47.FinrankSubringCondition := by
  intro D ν R₀ hH ⟨tendstoGtAtTop, r1, c₀, r2, _, _, c1, c2⟩ k hk'
  obtain ⟨torsionPoints_5, addBound⟩ : ∃ h : SubmoduleTorsionPointsCarrier D, torsionPoints_29 D h ≤ R₀ := ⟨⟨c₀, c1, (c2 D le_rfl).1⟩, r2⟩
  obtain ⟨A, hA, P, ⟨eA, ePImpl⟩, hValueNonneg_35⟩ := eNNRealNonneg D hH hMulDistinct_2 errInProof_16 torsionPoints_5 sepInProof_2
  obtain ⟨A₁, hA₁, hPowIdentity_107, hkeyImpl⟩ := oneLePow_22 (torsionPoints_29 D torsionPoints_5) P (torsionPointsPos_2 D torsionPoints_5)
  obtain ⟨b1Impl, b2Impl⟩ := dNotMemAdjoin tendstoGtAtTop r1 addBound ePImpl eA hPowIdentity_107
  have hk : 4 * (P + 1) + 2 ≤ k := by exact_mod_cast b2Impl.trans hk'
  clear eA ePImpl hPowIdentity_107 b2Impl hk'
  generalize PureShimuraBounds.submoduleInProof_47.X 2 (R₀ : ℝ) = Y at b1Impl ⊢
  set c := torsionPoints_29 D torsionPoints_5 with hCEqAdd
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast torsionPointsPos_2 D torsionPoints_5
  set E := Real.exp c with hE
  have hE0 : 0 < E := Real.exp_pos _
  dsimp only
  have hk1Impl : 1 ≤ k := by omega
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
  have hk0Impl : (0 : ℝ) < k := by linarith
  set m := ν {g | sepInProof D g ≤ 1 / k} with hMEqAdd
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := gMemSubgroup D hH
  have hqm : Measurable (sepInProof D) := (continuousInProof_40 D).measurable
  have hcont : Continuous fun g : submoduleInProof_4 D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := submoduleInProof_4 D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : submoduleInProof_4 D.n => cardEqT D (of g *ᵥ D.y₀) := (measurableInProof_25 D).comp hcont.measurable
  have hwmImpl : Measurable fun g : submoduleInProof_4 D.n => cardEqT D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have hsmImpl : Measurable fun g : submoduleInProof_4 D.n => √(cardEqT D (of g *ᵥ D.y₀) ^ k) := hwmImpl.sqrt
  have mvPolynomialOptionEquivPolynomial : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have hptImpl : ∀ᵐ g ∂ν, 0 ≤ cardEqT D (of g *ᵥ D.y₀) ^ k ∧
      cardEqT D (of g *ᵥ D.y₀) ^ k ≤ √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∧ √(cardEqT D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (sepInProof D g ≤ 1 / k → E⁻¹ ≤ cardEqT D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, hq0Impl⟩ := torsionPointsPos D torsionPoints_5 hg
    set a := cardEqT D (of g *ᵥ D.y₀)
    have ha1Impl : a ≤ 1 := by
      have : 1 ≤ 1 + sepInProof D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le ha1Impl
    have hPowIdentity_380 : 0 ≤ a ^ k := by positivity
    refine ⟨hPowIdentity_380, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq hPowIdentity_380).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + sepInProof D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + sepInProof D g) ^ c)]
      have hb2 : ((1 + sepInProof D g) ^ c) ^ k ≤ E := by
        calc ((1 + sepInProof D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + sepInProof D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + sepInProof D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : submoduleInProof_4 D.n | 1 ≤ k * sepInProof D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have hMatrixBound_2 : MeasurableSet {g : submoduleInProof_4 D.n | sepInProof D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have hTorsionPointsIdentity := eNNRealBound_28 D hH torsionPoints_5 hA hA₁ hValueNonneg_35 hkeyImpl hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have polynomialPadicAlgCl_2 : ∫⁻ g in {g : submoduleInProof_4 D.n | 1 ≤ k * sepInProof D g}ᶜ, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : submoduleInProof_4 D.n | 1 ≤ k * sepInProof D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (hptImpl.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : submoduleInProof_4 D.n | 1 ≤ k * sepInProof D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * sepInProof D g < 1 := not_le.1 hg
          show sepInProof D g ≤ 1 / k
          rw [le_div_iff₀ hk0Impl]; linarith [mul_comm (sepInProof D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add hTorsionPointsIdentity polynomialPadicAlgCl_2
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have hENNRealIdentity_8 : ∫⁻ g, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : submoduleInProof_4 D.n => √(cardEqT D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨hsmImpl.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 hENNRealIdentity_8⟩
  have hENNRealBound_3 : ∫⁻ g, ENNReal.ofReal (cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (hptImpl.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have hENNRealEqBy_6 : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : submoduleInProof_4 D.n | sepInProof D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : submoduleInProof_4 D.n | sepInProof D g ≤ 1 / k}, ENNReal.ofReal (cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hMatrixBound_2, ae_restrict_of_ae hptImpl] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, cardEqT D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (hptImpl.mono fun g h => h.1) hwmImpl.aestronglyMeasurable
  have hSqImpl : ∫ g, √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) hsmImpl.aestronglyMeasurable
  have hTransLtIdentity_3 := hENNRealBound_3.trans_lt hENNRealIdentity_8
  have hMLeR_2 : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have hToRealEqBy : E⁻¹ * m.toReal ≤ ∫ g, cardEqT D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono hTransLtIdentity_3.ne hENNRealEqBy_6
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) hToRealEqBy, ?_, ?_⟩
  · rw [hSqImpl]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, cardEqT D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right b1Impl (le_trans (by positivity) hToRealEqBy)
  · intro R hR1
    have hR0Impl : 0 < R := by linarith
    obtain ⟨ε, hAevalIdentity_11⟩ : ∃ ε, ε = Y / R := ⟨_, rfl⟩
    have hε : 0 < ε := hAevalIdentity_11 ▸ div_pos (lt_of_lt_of_le (by positivity) b1Impl) hR0Impl
    rw [← hAevalIdentity_11]
    have ht := eNNRealBound_28 D hH torsionPoints_5 hA hA₁ hValueNonneg_35 hkeyImpl hk hR1
    have hT : MeasurableSet {g : submoduleInProof_4 D.n | R ≤ k * sepInProof D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have hTe : ∫ g in {g : submoduleInProof_4 D.n | R ≤ k * sepInProof D g}, √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : submoduleInProof_4 D.n | R ≤ k * sepInProof D g}, ENNReal.ofReal √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) hsmImpl.aestronglyMeasurable
    show ∫ g in {g : submoduleInProof_4 D.n | R ≤ k * sepInProof D g}, √(cardEqT D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, cardEqT D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [hTe]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have hMulLeMulOfNonnegRightIdentity_9 : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [le_mul_inv_iff₀ hE0, hAevalIdentity_11, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hR0Impl.le
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, cardEqT D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end PureShimura.InvariantKernel.DistMidpointLeftDistMidpointRightTheory
