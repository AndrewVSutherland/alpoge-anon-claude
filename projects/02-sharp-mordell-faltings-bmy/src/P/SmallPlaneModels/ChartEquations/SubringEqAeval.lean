module
public import P.SmallPlaneModels.SectionLatticeNorms.AbelianVarietyConditionMono
public import P.SmallPlaneModels.SectionLatticeNorms.NatDegreeMonomialLeAsSumRange

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField AbcStatement MvPolynomial

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

private theorem univIdentity_9 {α : Type} {m : ℕ} (μ : α →₀ ℕ) (hμ : Finsupp.weight 1 μ = m) :
    ∃ τ : Fin m → α, ∀ (L : Type) [CommMonoid L] (f : α → L), ∏ i, f (τ i) = μ.prod fun a n => f a ^ n := by
  classical
  obtain ⟨l, computableGt_294⟩ : ∃ l, l = μ.toMultiset.toList := ⟨_, rfl⟩
  have hl : l.length = m := by
    rw [computableGt_294, Multiset.length_toList, Finsupp.card_toMultiset, ← hμ, Finsupp.weight_apply]
    exact Finsupp.sum_congr fun _ _ => by simp
  subst hl
  refine ⟨fun i => l[i.1], fun L _ f => ?_⟩
  rw [Fin.prod_univ_fun_getElem, computableGt_294, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  simp [Finsupp.prod, Finsupp.count_toMultiset]

private theorem sumEqMulVec {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m r : Type} [Fintype m]
    [Fintype r] (A : Matrix m r F) (g : r → F) (b : m → V) :
    ∑ l, g l • ∑ j, A j l • b j = ∑ j, (A.mulVec g) j • b j := by
  simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

private theorem yEqZ_2 {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m : Type} [Fintype m]
    {b : m → V} (hb : LinearIndependent F b) {u v : m → F} (h : ∑ j, u j • b j = ∑ j, v j • b j) : u = v := by
  have := Fintype.linearIndependent_iff.mp hb (u - v) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem univLeAdd {α : Type} [Finite α] {m : ℕ} (e : ∀ o, α → K o) (M : Ω → ℕ)
    (b : ∀ o, Fin (M o) → K o) (T : ∀ o, (Fin m → α) → Fin (M o) → F o) (hT : ∀ o τ j, ht (T o τ j) ≤ H o)
    (hTe : ∀ o τ, ∏ i, e o (τ i) = ∑ j, T o τ j • b o j) (P : MvPolynomial α (subringInProof_31 F H))
    (hP : P.IsHomogeneous m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ o, ∃ y : Fin (M o) → F o, (∀ j, ht (y j) ≤ C * max 1 (H o)) ∧
      aeval (e o) (P.map (subringInProof_31.valueImpl o)) = ∑ j, y j • b o j := by
  classical
  obtain ⟨C, hC0Impl, hC⟩ := subringInProof_31.valueNonneg_183 P
  choose τ hτ using fun μ : P.support => univIdentity_9 μ.1 (hP (mem_support_iff.mp μ.2))
  set S := P.support.attach
  refine ⟨Real.log S.card + S.card * (C + 1), by positivity, fun o =>
    ⟨fun j => ∑ μ ∈ S, (P.coeff μ.1).1 o * T o (τ μ) j, fun j => ?_, ?_⟩⟩
  · have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    refine (sumLeCard_2 _ _).trans ?_
    have hs : ∑ μ ∈ S, ht ((P.coeff μ.1).1 o * T o (τ μ) j) ≤ ∑ μ ∈ S, (C + 1) * max 1 (H o) :=
      Finset.sum_le_sum fun μ _ => (mulLeAdd_2 _ _).trans <| by
        have h1 : ht ((P.coeff μ.1).1 o) ≤ C * max 1 (H o) := by simpa [MvPolynomial.coeff_map] using hC μ.1 o
        linarith [hT o (τ μ) j, le_max_right 1 (H o)]
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hl := Real.log_natCast_nonneg S.card
    nlinarith
  · conv_lhs => rw [P.as_sum, ← Finset.sum_attach]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, subringInProof_31.valueEqAlgebraMap_2,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← hτ μ, hTe, ← Algebra.smul_def, Finset.smul_sum]
    simp only [smul_smul]

theorem subringInProof_31.subringEqAeval {α ι : Type} [Finite α] [Fintype ι] {m : ℕ} (e : ∀ o, α → K o)
    (he : ∀ o, AbelianVarietyCondition (F o) m (e o) (H o)) (Φ : ι → MvPolynomial α (subringInProof_31 F H))
    (Ψ : MvPolynomial α (subringInProof_31 F H)) (hΦ : ∀ i, (Φ i).IsHomogeneous m) (hΨ : Ψ.IsHomogeneous m)
    (h : ∀ o, aeval (e o) (Ψ.map (subringInProof_31.valueImpl o)) ∈
      Submodule.span (F o) (Set.range fun i => aeval (e o) ((Φ i).map (subringInProof_31.valueImpl o)))) :
    ∃ c : ι → subringInProof_31 F H, ∀ o, aeval (e o) (Ψ.map (subringInProof_31.valueImpl o)) =
      ∑ i, (c i).1 o • aeval (e o) ((Φ i).map (subringInProof_31.valueImpl o)) := by
  classical
  have heImpl : ∀ o, ∃ (M : ℕ) (b : Fin M → K o), LinearIndependent (F o) b ∧ ∀ τ : Fin m → α,
      ∃ T : Fin M → F o, (∀ j, ht (T j) ≤ H o) ∧ ∏ i, e o (τ i) = ∑ j, T j • b j := he
  choose M b hb hT using heImpl
  choose T hTleImpl hTeqImpl using hT
  obtain ⟨hToFinsetToMultiset, hToFinsetToMultiset_2, hψ⟩ := univLeAdd e M b T hTleImpl hTeqImpl Ψ hΨ
  choose hLam_24 hAlgebraMapIdentity_54 hIsInvertible using hψ
  choose toFinsetToMultiset_2 toFinsetToMultiset coeffInProof_58 using fun i => univLeAdd e M b T hTleImpl hTeqImpl (Φ i) (hΦ i)
  choose toFinsetToMultiset_3 hyΦ hRootIffIdentity using coeffInProof_58
  choose addSubgroupInProof_2 hLeMaxRightIdentity_2 hCr using fun k : ℕ => mulVecEqAdd (Fin k)
  set D := ∑ k ∈ Finset.range (Fintype.card ι + 1), addSubgroupInProof_2 k
  set Bc := hToFinsetToMultiset + ∑ i, toFinsetToMultiset_2 i
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => hLeMaxRightIdentity_2 k
  have hValueNonneg_82 : 0 ≤ Bc := add_nonneg hToFinsetToMultiset_2 (Finset.sum_nonneg fun i _ => toFinsetToMultiset i)
  have aevalElim_16 : ∀ o, ∃ c : ι → F o, (∀ i, ht (c i) ≤ D * (Bc * max 1 (H o) + 1)) ∧
      aeval (e o) (Ψ.map (subringInProof_31.valueImpl o)) =
        ∑ i, c i • aeval (e o) ((Φ i).map (subringInProof_31.valueImpl o)) := by
    intro o
    set φ : ι → K o := fun i => aeval (e o) ((Φ i).map (subringInProof_31.valueImpl o))
    obtain ⟨κ, a, ha, hspanImpl, hli⟩ : ∃ (κ : Type) (a : κ → ι), Function.Injective a ∧
        Submodule.span (F o) (Set.range (φ ∘ a)) = Submodule.span (F o) (Set.range φ) ∧
        LinearIndependent (F o) (φ ∘ a) := exists_linearIndependent' (F o) φ
    have : Finite κ := Finite.of_injective a ha
    set k := Nat.card κ
    set hCardEquiv := Finite.equivFin κ
    set a' : Fin k → ι := a ∘ hCardEquiv.symm
    have ha' : Function.Injective a' := ha.comp hCardEquiv.symm.injective
    have linearIndependentInProof_54 : LinearIndependent (F o) (φ ∘ a') := hli.comp _ hCardEquiv.symm.injective
    have hspan' : Submodule.span (F o) (Set.range (φ ∘ a')) = Submodule.span (F o) (Set.range φ) := by
      rw [← hspanImpl]
      exact congrArg _ (hCardEquiv.symm.surjective.range_comp (φ ∘ a))
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (F o)).mp (by rw [hspan']; exact h o)
    set A : Matrix (Fin (M o)) (Fin k) (F o) := Matrix.of fun j l => toFinsetToMultiset_3 (a' l) o j
    have hφA : ∀ l, φ (a' l) = ∑ j, A j l • b o j := fun l => hRootIffIdentity (a' l) o
    have hA : LinearIndependent (F o) A.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hFactorialBound : A.mulVec g = 0 := by
        funext j
        have := congrFun hg j
        simpa [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, mul_comm] using this
      refine Fintype.linearIndependent_iff.mp linearIndependentInProof_54 g ?_
      simp only [Function.comp_apply, hφA]
      rw [sumEqMulVec A g (b o), hFactorialBound]
      simp
    have gam_3 : A.mulVec d = hLam_24 o := yEqZ_2 (hb o) (by
      rw [← sumEqMulVec, ← hIsInvertible o, ← hd]
      simp only [Function.comp_apply, hφA])
    have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    have hB0 : 0 ≤ Bc * max 1 (H o) := mul_nonneg hValueNonneg_82 (by linarith)
    have hAle : ∀ j l, ht (A j l) ≤ Bc * max 1 (H o) := fun j l => (hyΦ (a' l) o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le hToFinsetToMultiset_2
        (Finset.single_le_sum (fun i _ => toFinsetToMultiset i) (Finset.mem_univ _))) (by linarith))
    have hMaxBound_3 : ∀ j, ht (hLam_24 o j) ≤ Bc * max 1 (H o) := fun j => (hAlgebraMapIdentity_54 o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => toFinsetToMultiset i)) (by linarith))
    have hdle := hCr k (F o) (Fin (M o)) A (hLam_24 o) d _ hB0 hA hAle hMaxBound_3 gam_3
    have hk : k ≤ Fintype.card ι := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective a ha
    have hAddBound_22 : addSubgroupInProof_2 k ≤ D :=
      Finset.single_le_sum (fun k _ => hLeMaxRightIdentity_2 k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    refine ⟨Function.extend a' d 0, fun i => ?_, ?_⟩
    · by_cases hi : ∃ l, a' l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [ha'.extend_apply]
        exact (hdle l).trans (mul_le_mul_of_nonneg_right hAddBound_22 (by linarith))
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, valueEqZero_19]
        exact mul_nonneg hD0 (by linarith)
    · rw [← hd]
      refine Fintype.sum_of_injective a' ha' _ _ (fun i hi => ?_) fun l => ?_
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_smul]
      · rw [ha'.extend_apply]
        rfl
  choose c hc hceq using aevalElim_16
  refine ⟨fun i => ⟨fun o => c o i, subringInProof_31.ringHomIffBind.mpr ⟨D * (Bc + 1), fun o => (hc o i).trans ?_⟩⟩, hceq⟩
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left 1 (H o)) hD0, mul_nonneg hD0 hValueNonneg_82]

end Arithmetic.CurveReduction
