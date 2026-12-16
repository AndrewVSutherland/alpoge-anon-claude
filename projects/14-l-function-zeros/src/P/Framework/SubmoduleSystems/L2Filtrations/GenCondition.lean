module
public import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift
import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace BiSupAddNonemptyIoiTheory
open RealValuedLattice submonoidEnd_2 RadialMetricAction
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem subBound_37 {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (triImpl : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (hvImpl : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x =>
    ⟨v i₀ - ρ (g i₀) x, Set.forall_mem_range.2 fun i => by linarith [hvImpl i₀ i, triImpl (g i₀) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ ?_, fun x y => ?_⟩
  · simpa [self] using ciInf_le (bdd (g j)) j
  · exact le_ciInf fun i => by linarith [hvImpl j i]
  · exact sub_le_comm.1 (le_ciInf fun i => by linarith [ciInf_le (bdd x) i, triImpl x y (g i)])

theorem addBound_372 {L : Type*} [Lattice L] [RealValuedLattice L] (x y w : L) : √(rankDistance x w) ≤ √(rankDistance x y) + √(rankDistance y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [relBound_4 x y w, Real.sq_sqrt (valueNonneg_8 x y), Real.sq_sqrt (valueNonneg_8 y w),
    Real.sqrt_nonneg (rankDistance x y), Real.sqrt_nonneg (rankDistance y w)]

variable [Infinite K]

theorem subLeGen {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    𝔞.submonoidEndSupportMonomial Λ f s z - 𝔟.submonoidEndSupportMonomial Λ g s z ≤ radius z * √(rankDistance (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨hHaSingleIdentity, ha', e₁, -, c₁⟩ := exists_liftImpl (Λ := Λ) ha (le_max_left f g)
  obtain ⟨limInProof_3, hb', e₂, -, c₂⟩ := exists_liftImpl (Λ := Λ) hb (le_max_right f g)
  have key := SaturatedFamily.subLeMatrix (matrixNeZero_4 (Λ.down (max f g) s)) hHaSingleIdentity limInProof_3 ha' hb' (Λ.Q (max f g) • z)
  rw [valuationIdentity_3] at key
  rw [← c₁, ← c₂, ← e₁, ← e₂, addIdentity_27, genIdentity_7, genIdentity_7, ← genIdentity_2, genIdentity_7, SaturatedFamily.submonoidEndSupportMonomial, SaturatedFamily.submonoidEndSupportMonomial,
    ← sub_div, div_le_iff₀ (starPosLt Λ _)]
  linarith

def GenCondition_4 (s : OnePoint K) (z : M.F) (c : submonoidEnd_2 Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.submonoidEndSupportMonomial Λ f s z) ∧ ∀ x y, c x - c y ≤ radius z * √(rankDistance x y)

theorem existsSubmonoidEndGenCondition (s : OnePoint K) (z : M.F) : ∃ c : submonoidEnd_2 Λ M → ℝ, GenCondition_4 s z c := by
  obtain ⟨c, hc, evalBoundInProof⟩ := @subBound_37 _ (Σ _ : ℕ, {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree}) ⟨⟨0, _, (SaturatedFamily.constEqZero ⊤).1⟩⟩
    (fun x y : submonoidEnd_2 Λ M => radius z * √(rankDistance x y)) (fun x => by simp [valueEqZero_30])
    (fun x y w => by simpa only [← mul_add] using mul_le_mul_of_nonneg_left (addBound_372 x y w) (valueNonneg z))
    (fun i => gen Λ i.1 i.2.1 i.2.2) (fun i => i.2.1.submonoidEndSupportMonomial Λ i.1 s z) fun i j => subLeGen i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => hc ⟨f, 𝔟, h⟩, evalBoundInProof⟩

theorem tendstoGtAtTop_79 {L : Type*} [Lattice L] [RealValuedLattice L] {c : L → ℝ} {C : ℝ}
    (evalBoundInProof : ∀ x y, c x - c y ≤ C * √(rankDistance x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => rankDistance x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  have h0 : Tendsto (fun n => |C| * √(rankDistance x (u n))) atTop (𝓝 0) := by simpa using h.sqrt.const_mul |C|
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0)
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg (rankDistance x (u n)))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(evalBoundInProof _ _).trans (by rwa [supCommInfCommEq]), (evalBoundInProof _ _).trans hC⟩

theorem tendstoGtAtTop_8 {L : Type*} [Lattice L] [RealValuedLattice L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => rankDistance x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h)
  rw [Real.dist_eq, supCommInfCommEq]
  exact subBound _ _

theorem tendstoBound_24 {x y : submonoidEnd_2 Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → SaturatedFamily M) (ha : ∀ n, (𝔞 n).HasFiniteDegree)
    (hb : ∀ n, (𝔟 n).HasFiniteDegree), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => rankDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => rankDistance y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb hx hy using fun n : ℕ => genBound_4 (Λ := Λ) x y (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine ⟨f, fun n => (𝔞 n).algebraicIndependentAlgebraic (𝔟 n), fun n => (𝔟 n).degreeOfLeN (𝔞 n), fun n => (ha n).algebraicIndependentAlgebraic (hb n),
    fun n => (hb n).degreeOfLeN (ha n), fun n => (SaturatedFamily.iffIffConst.2 fun _ => inf_le_right).trans SaturatedFamily.leSupLeftLeSupRightLe,
    squeeze_zero (fun n => valueNonneg_8 _ _) (fun n => ?_) lim, squeeze_zero (fun n => valueNonneg_8 _ _) (fun n => ?_) lim⟩
  · rw [genIdentity_8 _ (ha n) (hb n), ← sup_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_left (addBound_35 ..) (valueNonneg_8 ..)).trans (by linarith [hx n, hy n])
  · rw [genIdentity_2 _ (hb n) (ha n), ← inf_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_right (addBound_35 ..) (valueNonneg_8 ..)).trans (by linarith [hx n, hy n])

theorem evalEqGerm (x : submonoidEnd_2 Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → SaturatedFamily M) (ha : ∀ n, (𝔞 n).HasFiniteDegree),
    Tendsto (fun n => rankDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := tendstoBound_24 (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K)

theorem matrixIdentity_801 (z : M.F) : 𝔟.submonoidEndSupportMonomial Λ 0 s z = 𝔟.isIntegralToSubring (toZeroMatrix s) z := by simp [SaturatedFamily.submonoidEndSupportMonomial, Frobenius.Q]

theorem ackMembershipIdentity_5 (z : M.F) : 𝔟.submonoidEndSupportMonomial (Frobenius.ackMembership K) f s z = 𝔟.isIntegralToSubring (toZeroMatrix s) z := by simp [SaturatedFamily.submonoidEndSupportMonomial]

theorem valueEqZero_560 : 𝔟.submonoidEndSupportMonomial Λ f s 0 = 0 := by
  rw [SaturatedFamily.submonoidEndSupportMonomial, RadialMetricAction.valueEqZero_10, SaturatedFamily.isConstructibleMemAsIdeal (matrixNeZero_4 _), zero_div]

theorem natAbsEqAdd_4 (z : M.F) (a : ℝ) : 𝔟.submonoidEndSupportMonomial Λ f s (z.shift a) = 𝔟.submonoidEndSupportMonomial Λ f s z + a * 𝔟.rank := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := (starPosLt Λ f).ne'
  have e : Λ.Q f • z.shift a = (Λ.Q f • z).shift ((Λ.Q f : ℝ) * a) := by
    ext b
    rw [L2Filtration.stepBoundInProof (Λ.starPos f).ne', L2Filtration.natAbsEqStep, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof (Λ.starPos f).ne']
    field_simp
  rw [SaturatedFamily.submonoidEndSupportMonomial, SaturatedFamily.submonoidEndSupportMonomial, e, SaturatedFamily.natAbsEqAdd_2 (matrixNeZero_4 _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem subBound_38 {limInProof_3 : SaturatedFamily M} (h : limInProof_3 ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.submonoidEndSupportMonomial Λ f s z - limInProof_3.submonoidEndSupportMonomial Λ f s z ≤ 𝔟.submonoidEndSupportMonomial Λ f s z' - limInProof_3.submonoidEndSupportMonomial Λ f s z' := by
  simp only [SaturatedFamily.submonoidEndSupportMonomial, div_sub_div_same]
  refine div_le_div_of_nonneg_right (SaturatedFamily.subBound_11 (matrixNeZero_4 _) 𝔟 limInProof_3 h fun a => ?_) (starPosLt Λ f).le
  simpa only [L2Filtration.stepBoundInProof (Λ.starPos f).ne'] using hz _

theorem negOneSmulNegNeZeroEq : 𝔟.fiber (onePointMatrix (toZeroMatrix s)) = 𝔟.fiber (homogeneousCoords s) := by
  induction s using OnePoint.rec with
  | infty => simpa [onePointMatrix, toZeroMatrix, homogeneousCoords] using SaturatedFamily.matrixMatrixIdentityEq (𝔟 := 𝔟) (c := -1) (homogeneousCoords OnePoint.infty) (by simp)
  | coe a => simp [onePointMatrix, toZeroMatrix, homogeneousCoords]

theorem ackMembershipEqMatrix {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.submonoidEndSupportMonomial (Frobenius.ackMembership K) f s z = conePairing (L2Filtration.ofLatticeElement (𝔟.at (Frobenius.ackMembership K) f s)) z := by
  rw [ackMembershipIdentity_5, SaturatedFamily.matrixIdentity_154 (matrixNeZero_4 s) 𝔟 h₀ h₁, negOneSmulNegNeZeroEq, SaturatedFamily.at, Frobenius.ackMembershipEqS]
end Level

namespace GenCondition_4
variable {s : OnePoint K} {z z' : M.F} {c c' : submonoidEnd_2 Λ M → ℝ}

theorem tendstoGtAtTop_5 (h : GenCondition_4 s z c) {x : submonoidEnd_2 Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → SaturatedFamily M} {ha : ∀ n, (𝔞 n).HasFiniteDegree}
    (lim : Tendsto (fun n => rankDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).submonoidEndSupportMonomial Λ (f n) s z) atTop (𝓝 (c x)) :=
  (tendstoGtAtTop_79 h.2 lim).congr fun _ => h.1 _ _ _

theorem coeffEqSupport (h : GenCondition_4 s z c) (S : M.Sub Unit) : c (coeffEqSupport Λ S) = conePairing (L2Filtration.ofLatticeElement S) z := by
  rw [genIdentity_6, h.1, matrixIdentity_801, SaturatedFamily.constEqMatrix_2 (matrixNeZero_4 s)]

theorem aevalIff (h : GenCondition_4 s 0 c) (x : submonoidEnd_2 Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  exact tendsto_nhds_unique (by simpa only [valueEqZero_560] using h.tendstoGtAtTop_5 lim) tendsto_const_nhds

theorem natAbsInProof {a : ℝ} (h : GenCondition_4 s z c) (h' : GenCondition_4 s (z.shift a) c') (x : submonoidEnd_2 Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  exact tendsto_nhds_unique (by simpa only [natAbsEqAdd_4] using h'.tendstoGtAtTop_5 lim)
    (by simpa only [genIdentity_7] using (h.tendstoGtAtTop_5 lim).add ((tendstoGtAtTop_8 lim).const_mul a))

theorem monotoneGtAdd (h : GenCondition_4 s z c) (h' : GenCondition_4 s z' c') {x y : submonoidEnd_2 Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, hle, la, lb⟩ := tendstoBound_24 hxy
  exact le_of_tendsto_of_tendsto' ((h.tendstoGtAtTop_5 la).sub (h.tendstoGtAtTop_5 lb)) ((h'.tendstoGtAtTop_5 la).sub (h'.tendstoGtAtTop_5 lb))
    fun n => subBound_38 (𝔞 n) (f n) s (hle n) hz

theorem matrixIdentity_59 {c : submonoidEnd_2 (Frobenius.ackMembership K) M → ℝ} (h : GenCondition_4 s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : submonoidEnd_2 (Frobenius.ackMembership K) M) : c x = conePairing (L2Filtration.ofLatticeElement (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  have evalBoundInProof : ∀ u v : submonoidEnd_2 (Frobenius.ackMembership K) M,
      conePairing (L2Filtration.ofLatticeElement (u.1 s)) z - conePairing (L2Filtration.ofLatticeElement (v.1 s)) z ≤ radius z * √(rankDistance u v) := fun u v => by
    rw [matrixIdentity _ z, matrixIdentity _ z]
    refine (le_abs_self _).trans ((matrixLeDist_2 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (valueNonneg z)))
    rw [← Real.sqrt_sq dist_nonneg, L2Filtration.distIdentity_19]
    exact Real.sqrt_le_sqrt ((submonoidEnd_2.iffSubBoundMonotone u v _).1 le_rfl s)
  have t : Tendsto (fun n => conePairing (L2Filtration.ofLatticeElement ((gen (Frobenius.ackMembership K) (f n) (𝔞 n) (ha n)).1 s)) z) atTop (𝓝 (c x)) :=
    (h.tendstoGtAtTop_5 lim).congr fun n => ackMembershipEqMatrix (𝔞 n) (f n) s h₀ h₁
  exact tendsto_nhds_unique t (tendstoGtAtTop_79 evalBoundInProof lim)
end GenCondition_4

end BiSupAddNonemptyIoiTheory
end BinaryForms
end ArithmeticProofFramework
