module
public import P.Framework.PointHyperplaneModels.CellDecompositions.TilesHz
@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I : Type} [Fintype I]
theorem iffSubCoord {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (piSubspace A).1 ↔ ∀ j, s j ∈ analyticAtIdentity (A j) :=
  iffEquivIdentity A s
theorem coordIff_5 {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ analyticAtIdentity (S.map (coordImpl K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  refine ⟨fun h => (by simpa [arithmeticActionEqSum, coordImpl, Fin.val_inj] using congrFun h ()), fun h => ?_⟩
  funext u
  simpa [arithmeticActionEqSum, coordImpl, Fin.val_inj] using h
theorem submoduleSystemSub_11 (X : SaturatedFamily M) {u : M.toSubmoduleSystem.subalgebraEnd} (hu : u * u = u) (hX : ∀ e, (X.b e).DerivationIntermediateFieldCondition u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.supportMemIdeal γ q).DerivationIntermediateFieldCondition u.1 := by
  have := hu
  have h : X.supportMemIdeal γ q ≤ SubmoduleSystem.Sub.subInProof_18 u (X.supportMemIdeal γ q) := by
    refine iSup_le fun e => (SubmoduleSystem.Sub.galoisConnectionSub u).le_iff_le.1 ?_
    rw [SubmoduleSystem.Sub.subtypeSubmoduleEq]
    refine le_trans (SubmoduleSystem.Sub.iffIffConst.2 fun y hy => ?_)
      (le_iSup (fun e => ((X.b e).comap (symPowMatrix γ e)).map (trunc K q e)) e)
    obtain ⟨z, hz, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
    obtain ⟨w, hw, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hz
    refine SubmoduleSystem.Sub.specIffTop.2 ⟨fun i => u.1 (w i), ?_, rfl⟩
    show arithmeticAction M.W _ (fun i => u.1 (w i)) ∈ (X.b e).1
    rw [SubmoduleSystem.arithmeticActionIdentity_32]
    exact hX e _ hw
  exact fun x hx => h hx
theorem leDivIffMulLeMulCommMem (X : SaturatedFamily M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ
    < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (GradedFamily.pull r (X.supportMemIdeal γ) n).1) (ixImpl : Fin m →
        Fin n)
    (hix : ∀ b, (ixImpl b : ℕ) = r * b + ρ) : (fun b => s (ixImpl b)) ∈ (X.supportMemIdeal γ m).1 := by
  have hm' : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le (by omega)).2
    (by rw [mul_comm]; omega)
  have hs' := (iInf_le (fun ρ' : Fin r => (X.supportMemIdeal γ _).comap (comapEqValuation K r ρ' n)) ⟨ρ, hρ⟩) hs
  rw [← X.truncIdentity hγ hm']
  refine ⟨_, hs', funext fun b => ?_⟩
  have hb : (b : ℕ) < (n + r - 1 - ρ) / r := lt_of_lt_of_le b.2 hm'
  rw [arithmeticActionEqSum, Finset.sum_eq_single ⟨b, hb⟩ (fun j _ hj => by
      rw [show trunc K m _ b j = 0 from ite_eq_right fun h => hj (Fin.ext h.symm), zero_smul]) (by
          simp),
    show trunc K m _ b ⟨b, hb⟩ = 1 from ite_eq_left rfl, one_smul, arithmeticActionEqSum,
    Finset.sum_eq_single (ixImpl b) (fun i _ hi => by
      rw [show comapEqValuation K r ρ n ⟨b, hb⟩ i = 0 from ite_eq_right fun h => hi (Fin.ext (h.trans (hix
          b).symm)), zero_smul])
      (by simp),
    show comapEqValuation K r ρ n ⟨b, hb⟩ (ixImpl b) = 1 from ite_eq_left (hix b), one_smul]
theorem addIff_18 {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  constructor
  · intro h
    rcases lt_trichotomy a x with hax | rfl | hax
    · exact Or.inl hax
    · exact Or.inr ⟨rfl, by linarith⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show x + 1 ≤ a by omega) (show 0 ≤ r by omega)]
  · rintro (hax | ⟨rfl, h⟩)
    · nlinarith [mul_le_mul_of_nonneg_left (show a + 1 ≤ x by omega) (show 0 ≤ r by omega)]
    · linarith
namespace SubalgebraEndIdemSupportIdentityData_3
variable {F : SubalgebraEndIdemSupportIdentityData_3 M I} {x : I → ℤ}
theorem InlCondition.stepIffAdd {c : BinaryForms.TopIntSmulSubData M} {f : I → ℤ} (hc : F.InlCondition c f) (X : SaturatedFamily M) (γ : Matrix (Fin 2)
    (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ analyticAtIdentity (X.oneLeValuation γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.supportMemIdeal γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ analyticAtIdentity (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have hA : ∀ i : Fin (2 * c.R + 1), c.z.step ((c.R : ℝ) - (i : ℕ) + if (i : ℕ) < (j : ℕ) then 1
      else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.polynomialIdentity_2]; congr 1; split_ifs <;> push_cast <;> ring
  have hB : c.z.step ((c.R : ℝ) - (j : ℕ) + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by
    rw [← hc.polynomialIdentity_2]; congr 1; push_cast; ring
  have hC : c.z'.step ((j : ℕ) - (c.R : ℝ)) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by
    rw [← hc.stepIdentity_8]; congr 1; push_cast; ring
  simp only [SaturatedFamily.oneLeValuation, hA, hB, hC, iffIffAddIff, addIff_6]
  constructor
  · rintro ⟨⟨u, hu, v, hvImpl, rfl⟩, hy⟩
    obtain ⟨s, ⟨hsJImpl, boundedDegree_140⟩, rfl⟩ := (coordIff_5 j).1 hu
    have hs := iffSubCoord.1 boundedDegree_140
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    have h1 : s j + v ∈ analyticAtIdentity (F.E ({k | (c.R : ℤ) - (j : ℕ) ≤ f k} ∩ {k | f k ≤ (c.R : ℤ) - (j : ℕ)}))
        := by
      rw [F.interIdentity_2]
      exact ⟨Submodule.add_mem _ hsj (hALe (F.stepIffWIdentityLe (by intro k hk; tiles)) hvImpl), hy⟩
    refine ⟨s, hsJImpl, hs, ?_⟩
    rw [← F.wIdentity_16 h1 (B := {k | f k = c.R - (j : ℕ)}) (by tiles), map_add, F.valueEqZero_53 hvImpl (by
        tiles),
      add_zero]
  · rintro ⟨s, hsJImpl, hs, rfl⟩
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    refine ⟨⟨s j, (coordIff_5 j).2 ⟨s, ⟨hsJImpl, iffSubCoord.2 hs⟩, rfl⟩, _, ?_, add_sub_cancel _
        _⟩,
      hALe (F.stepIffWIdentityLe (by intro k hk; tiles)) (F.zModMembership _ _)⟩
    refine F.wMembership_4 (Submodule.sub_mem _ (hALe (F.stepIffWIdentityLe (by intro k hk; tiles))
        (F.zModMembership _ _)) hsj)
      (B := {k | f k = c.R - (j : ℕ)}) ?_ (by tiles)
    simp only [map_sub, F.interIdentity, Set.inter_self, sub_self]
variable (F x) in
def subInProof_91 (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ piSubspace fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    piSubspace fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    piSubspace fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem sumIff_5 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ analyticAtIdentity (F.subInProof_91 x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ analyticAtIdentity (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  have rangeLeAdd_6 : ∀ (t : Fin (2 * R + 1) → M.W) u,
      arithmeticAction M.W (fun _ _ => (1 : K) : Matrix Unit (Fin (2 * R + 1)) K) t u = ∑ i, t i :=
    fun t u => (arithmeticActionEqSum _ t u).trans (by simp)
  constructor
  · intro hw
    obtain ⟨t, ⟨ht, addBound_7⟩, e⟩ := SubmoduleSystem.Sub.specIffTop.1 hw
    obtain ⟨a, ⟨haJ, hPowBound_85⟩, b, hb, rfl⟩ := SubmoduleSystem.Sub.addIff_3.1 ht
    have ha := iffSubCoord.1 hPowBound_85
    have hb' := iffSubCoord.1 hb
    have h3 := iffSubCoord.1 addBound_7
    refine ⟨a, haJ, ha, (Finset.sum_congr rfl fun i _ => ?_).trans ((rangeLeAdd_6 _ ()).symm.trans (congrFun
        e ()))⟩
    have hbiImpl : F.p {k | x k = R - (i : ℕ)} (b i) = 0 := F.valueEqZero_53 (hb' i) (by tiles)
    have h1 : (a + b) i ∈ analyticAtIdentity (F.E ({k | (R : ℤ) - (i : ℕ) ≤ x k} ∩ {k | x k ≤ (R : ℤ) - (i : ℕ)}))
        := by
      rw [F.interIdentity_2]
      exact ⟨Submodule.add_mem _ (ha i) (hALe (F.stepIffWIdentityLe (by intro k hk; tiles)) (hb' i)), h3 i⟩
    rw [← F.wIdentity_16 h1 (B := {k | x k = R - (i : ℕ)}) (by tiles), Pi.add_apply, map_add, hbiImpl,
        add_zero]
  · rintro ⟨s, hsJImpl, hs, rfl⟩
    have hq : ∀ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) ∈ analyticAtIdentity (F.E {k | (R : ℤ) - (i :
        ℕ) ≤ x k}) :=
      fun i => hALe (F.stepIffWIdentityLe (by intro k hk; tiles)) (F.zModMembership _ _)
    refine SubmoduleSystem.Sub.specIffTop.2 ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨SubmoduleSystem.Sub.addIff_3.2 ⟨s, ⟨hsJImpl,
      iffSubCoord.2 hs⟩, _, iffSubCoord.2 fun i => ?_, add_sub_cancel s _⟩, iffSubCoord.2 fun i =>
        hALe (F.stepIffWIdentityLe (by intro k hk; tiles)) (F.zModMembership _ _)⟩, funext fun u => rangeLeAdd_6 _ u⟩
    refine F.wMembership_4 (Submodule.sub_mem _ (hq i) (hs i)) (B := {k | x k = R - (i : ℕ)})
        ?_ (by tiles)
    simp only [map_sub, F.interIdentity, Set.inter_self, sub_self]
theorem hsSumIff {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (hJImpl : ∀ m, J.DerivationIntermediateFieldCondition (F.p {k | h
    k = m})) :
    F.finrankIdentityLowRange h (F.subInProof_91 x R J) := by
  intro m w hw
  obtain ⟨s, hsJImpl, hs, rfl⟩ := sumIff_5.1 hw
  refine sumIff_5.2 ⟨fun i => F.p {k | h k = m} (s i), hJImpl m s hsJImpl, fun i => F.stepIffInterIdentityMem (hs i) (by
      tiles), ?_⟩
  simp only [map_sum, F.interIdentity, Set.inter_comm]
theorem idealBoundTBoundLe {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedFamily M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ :
    γ.det ≠ 0) :
    val (F.subInProof_91 x R (X.supportMemIdeal γ _)) ≤ X.rank := by
  obtain ⟨c, hR, hc⟩ := F.idealBound_2 hx
  subst hR
  rw [← F.subSubBoundEq (-x)]
  refine (RealValuedLattice.strictMonotoneLe (F.tBound_4 fun n z hz hz' => ?_)).trans (SaturatedFamily.swapIdentityEq hγ X c).le
  obtain ⟨s, hsJImpl, hs, rfl⟩ := sumIff_5.1 hz
  by_cases hn : -(c.R : ℤ) ≤ n ∧ n ≤ c.R
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {k | (-x) k = n}) fun k hk => hn ?_, F.emptyEqZero_3]
    · exact Submodule.zero_mem _
    · have := abs_le.1 (hx k); simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega
  set j : Fin (2 * c.R + 1) := ⟨(c.R + n).toNat, by omega⟩ with hJInvEqPow
  have hj : ((j : ℕ) : ℤ) = c.R + n := by simp only [hJInvEqPow]; omega
  have comp : ∀ (i : Fin (2 * c.R + 1)) (A : Set I), (∀ k ∈ A, x k = c.R - (i : ℕ)) →
      F.p A (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = F.p A (s i) := by
    intro i A hA
    rw [map_sum, Finset.sum_eq_single i (fun i' _ hi' => F.valueEqZero_53 (F.zModMembership _ _) fun k hk hk' =>
        hi' (Fin.ext (by have := hA k hk'; simp only [Set.mem_ofPred_eq] at hk; omega))) (by simp),
            F.interIdentity]
    exact F.stepIffInterIdentityEq (F.stepIff.2 (F.univEqW _)) fun k _ => ⟨fun h => h.1, fun h => ⟨h, hA k h⟩⟩
  rw [comp j _ fun k hk => by simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega]
  rw [F.stepIffInterIdentityEq (F.stepIff.2 (F.univEqW (s j))) (B' := {k | x k = c.R - (j : ℕ)}) fun k _ => by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]; omega]
  refine hALe (le_iSup (fun j : Fin (2 * c.R + 1) => X.oneLeValuation γ c.z c.R j ⊓ c.z'.step (j - c.R)) j)
    ((hc.stepIffAdd X γ j).2 ⟨s, hsJImpl, fun i => ?_, rfl⟩)
  split_ifs with hij
  · have h0 : F.p {k | x k = c.R - (i : ℕ)}
        (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = 0 :=
      F.valueEqZero_53 hz' fun k hk hk' => by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk hk'; omega
    rw [comp i {k | x k = c.R - (i : ℕ)} fun k hk => hk] at h0
    exact F.wMembership_4 (hs i) h0 (by tiles)
  · simpa using hs i
theorem pullIdentity_4 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedFamily M) (Λ : Frobenius K) (s₀ : OnePoint K)
    {w : I → ℤ} (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : BinaryForms.TopIntSmulSubData M}
    (hc : F.InlCondition c fun k => Λ.q * x k + w k) :
    (X.pull Λ).subInProof_12 (toZeroMatrix s₀) c =
      F.grImpl (-x) (F.grImpl w (F.subInProof_91 x R (X.supportMemIdeal (toZeroMatrix (Λ.up 1 s₀)) _))) := by
  have hq := Λ.q_pos
  have hdetImpl : ∀ t : OnePoint K, (toZeroMatrix t).det ≠ 0 := fun t => by
    rw [matrixEqOne_2]; exact one_ne_zero
  have hy : ∀ k, |Λ.q * x k + w k| ≤ ((Λ.q * R + (Λ.q - 1) : ℕ) : ℤ) := fun k => by
    have h1 := abs_le.1 (hx k)
    have h2 := hw k
    have h3 : (Λ.q : ℤ) * -R ≤ Λ.q * x k := mul_le_mul_of_nonneg_left h1.1 (by positivity)
    have h4 : (Λ.q : ℤ) * x k ≤ Λ.q * R := mul_le_mul_of_nonneg_left h1.2 (by positivity)
    rw [abs_le]; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; constructor <;> nlinarith
  obtain ⟨c', hR', hc'⟩ := F.idealBound_2 hy
  obtain ⟨hz, hz'⟩ := hc.eq hc'
  rw [← SaturatedFamily.submonoidEndIsomorphicEq (hdetImpl s₀) (X.pull Λ) c (hdetImpl s₀) (a := 1) (by simp) c' 0 (by rw [hz,
      Int.cast_zero, L2Filtration.natAbsEqX])
    (by rw [hz', Int.cast_zero, neg_zero, L2Filtration.natAbsEqX])]
  refine RealValuedLattice.aEqB_3 ?_ ?_
  swap
  · rw [F.subSubBoundEq, F.subSubBoundEq]
    refine (idealBoundTBoundLe hx X (hdetImpl _)).trans (le_of_eq ?_)
    rw [← (SaturatedFamily.pullIdentity_2 X Λ).1]
    exact (SaturatedFamily.swapIdentityEq (hdetImpl s₀) (X.pull Λ) c').symm
  refine iSup_le fun j => uLeV fun v hvImpl => ?_
  obtain ⟨s, hsJImpl, hs, rfl⟩ := (hc'.stepIffAdd (X.pull Λ) (toZeroMatrix s₀) j).1 hvImpl
  rw [SaturatedFamily.pullEqFam] at hsJImpl
  have hAddIdentity_176 : ((c'.R : ℕ) : ℤ) = Λ.q * R + Λ.q - 1 := by
    rw [hR']; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; ring
  obtain ⟨b0Impl, ρ', hLamBound_4, hj⟩ : ∃ b0Impl ρ', ρ' < Λ.q ∧ (j : ℕ) = Λ.q * b0Impl + ρ' :=
    ⟨_, _, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  have maxIdentity : ∀ k, (Λ.q : ℤ) * x k + w k = (c'.R : ℤ) - (j : ℕ) ↔
      x k = R - b0Impl ∧ w k = Λ.q - 1 - ρ' := by
    intro k
    have e : (c'.R : ℤ) - (j : ℕ) = Λ.q * ((R : ℤ) - b0Impl) + (Λ.q - 1 - ρ') := by
      rw [hAddIdentity_176, hj]; push_cast; ring
    rw [e]
    have h1 := addIff_18 (r := Λ.q) (a := (R : ℤ) - b0Impl) (u := Λ.q - 1 - ρ') (x := x k) (w := w k)
      (by omega) (by omega) (hw k).1 (hw k).2
    have h2 := addIff_18 (r := Λ.q) (a := x k) (u := w k) (x := (R : ℤ) - b0Impl) (w := Λ.q - 1 - ρ')
      (hw k).1 (hw k).2.le (by omega) (by omega)
    constructor
    · intro h; have := h1.1 h.symm.le; have := h2.1 h.le; omega
    · rintro ⟨h, h'⟩; rw [h, h']
  by_cases hb : b0Impl < 2 * R + 1
  swap
  · rw [F.valueEqZero_53 (F.stepIff.2 (F.univEqW (s j))) fun k _ hk => ?_]
    · exact Submodule.zero_mem _
    · have := (maxIdentity k).1 hk; have := abs_le.1 (hx k); omega
  let ixImpl : Fin (2 * R + 1) → Fin (2 * c'.R + 1) := fun b => ⟨Λ.q * b + ρ', by
    have hb' : ((b : ℕ) : ℤ) ≤ 2 * R := by omega
    have h1 : ((Λ.q * b + ρ' : ℕ) : ℤ) < 2 * (c'.R : ℤ) + 1 := by
      have h0 : (0 : ℤ) ≤ Λ.q := by positivity
      push_cast; rw [hAddIdentity_176]; nlinarith [mul_le_mul_of_nonneg_left hb' h0]
    exact_mod_cast h1⟩
  have hix : ∀ b, ((ixImpl b : Fin _) : ℕ) = Λ.q * b + ρ' := fun b => rfl
  have hlt : ∀ b : Fin (2 * R + 1), (ixImpl b : ℕ) < (j : ℕ) ↔ (b : ℕ) < b0Impl := fun b => by
    rw [hix, hj]; constructor <;> intro h <;> nlinarith
  have ht := leDivIffMulLeMulCommMem X (hdetImpl _) hLamBound_4 (m := 2 * R + 1) (by
    have h1 : ((Λ.q * (2 * R + 1) + ρ' : ℕ) : ℤ) < (2 * c'.R + 1 : ℕ) + Λ.q := by
      push_cast; rw [hAddIdentity_176]; nlinarith
    exact_mod_cast h1) hsJImpl ixImpl hix
  have tendstoGtElimDistinct : ∀ (b : Fin (2 * R + 1)) k, k ∈ {k | (c'.R : ℤ) - ((ixImpl b : ℕ) : ℤ) +
      (if (ixImpl b : ℕ) < (j : ℕ) then 1 else 0) ≤ Λ.q * x k + w k} →
      (R : ℤ) - (b : ℕ) ≤ x k ∧
        (x k = R - (b : ℕ) → (Λ.q - 1 - ρ' : ℤ) + (if (b : ℕ) < b0Impl then 1 else 0) ≤ w k) := by
    intro b k hk
    simp only [Set.mem_ofPred_eq, hlt] at hk
    have e : (c'.R : ℤ) - ((ixImpl b : ℕ) : ℤ) = Λ.q * ((R : ℤ) - (b : ℕ)) + (Λ.q - 1 - ρ') := by
      rw [hAddIdentity_176, hix]; push_cast; ring
    rw [e, add_assoc] at hk
    have hwk := hw k
    split_ifs at hk ⊢
    · have := (addIff_18 (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 1)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
    · have := (addIff_18 (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 0)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
  set u := ∑ b : Fin (2 * R + 1), F.p {k | x k = R - (b : ℕ)} (s (ixImpl b)) with starProjectionInProof
  have hu : u ∈ analyticAtIdentity (F.subInProof_91 x R (X.supportMemIdeal (toZeroMatrix (Λ.up 1 s₀)) (2 * R + 1))) :=
    sumIff_5.2 ⟨fun b => s (ixImpl b), ht, fun b => hALe (F.stepIffWIdentityLe fun k hk => (tendstoGtElimDistinct b k hk).1)
      (hs (ixImpl b)), rfl⟩
  have hu1 : u ∈ analyticAtIdentity (F.E {k | (Λ.q - 1 - ρ' : ℤ) ≤ w k}) :=
    Submodule.sum_mem _ fun b _ => F.stepIffInterIdentityMem (hs (ixImpl b)) fun k hk hk' => by
      have := (tendstoGtElimDistinct b k hk).2 hk'
      simp only [Set.mem_ofPred_eq]
      split_ifs at this <;> omega
  have hu2 : F.p {k | w k = Λ.q - 1 - ρ'} u ∈ analyticAtIdentity (F.E {k | -((R : ℤ) - b0Impl) ≤ (-x) k}) := by
    rw [starProjectionInProof, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [F.interIdentity]
    refine F.stepIffInterIdentityMem (hs (ixImpl b)) fun k hk hk' => ?_
    obtain ⟨h1, h2⟩ := hk'
    have := (tendstoGtElimDistinct b k hk).2 h2
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h2 ⊢
    split_ifs at this <;> omega
  have hfin := iffInjIsLocalHom (f := -x) (n := -((R : ℤ) - b0Impl)) 
    (iffInjIsLocalHom (f := w) (n := Λ.q - 1 - ρ') hu hu1) hu2
  convert hfin using 1
  rw [starProjectionInProof, map_sum, map_sum, Finset.sum_eq_single ⟨b0Impl, hb⟩ (fun b _ hb' => ?_) (by simp)]
  · rw [F.interIdentity, F.interIdentity, show ixImpl ⟨b0Impl, hb⟩ = j from Fin.ext (by rw [hix]; exact hj.symm)]
    refine F.stepIffInterIdentityEq (F.stepIff.2 (F.univEqW _)) fun k _ => ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.neg_apply]
    rw [maxIdentity k]
    constructor <;> intro h <;> omega
  · rw [F.interIdentity, F.interIdentity, F.valueEqZero_53 (F.stepIff.2 (F.univEqW _)) fun k _ hk => ?_]
    obtain ⟨⟨h1, -⟩, h3⟩ := hk
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h3
    exact hb' (Fin.ext (by simp only; omega))
end SubalgebraEndIdemSupportIdentityData_3
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
