module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.ToGeneralPositionImpl
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.AevalIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.Order
open MvPolynomial Arithmetic.V.EffectiveForm

variable (E : FieldCharZeroCharZeroQuotData)

theorem sumIdentity_332 {m : ℕ} (f : Fin m → E.K) {x : E.K} :
    x ∈ Submodule.span (subalgebraInProof_16 E.y) (Set.range f) ↔
      ∃ a : Fin m → E.K, (∀ k, a k ∈ subalgebraInProof_16 E.y) ∧ x = ∑ k, a k * f k := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

theorem aevalIff_89 (hTR : MvPolynomialTraceCondition) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (subalgebraInProof_16 E.y) (Set.range z))
    (hIntermediateFieldMembership : ∀ l, z l ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (subalgebraInProof_16 E.y) x →
      aeval E.y D * x ∈ O) (a : Fin g → E.K) (ha : ∀ k, a k ∈ subalgebraInProof_16 E.y) :
    (∃ n : ℕ, ∃ u ∈ O, (∑ k, a k * z k) ^ n = aeval E.y D * u) ↔
      ∀ l i, ∃ c ∈ subalgebraInProof_16 E.y,
        (∑ k, a k * intermediateFieldAdjoin_20 E θ (z k * z l)) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  have hx : ∑ k, a k * z k ∈ O := (sumIdentity_98 hO).mpr ⟨a, ha, rfl⟩
  have hzO : ∀ l, z l ∈ O := fun l => by
    rw [← SetLike.mem_coe, hO]; exact Submodule.subset_span ⟨l, rfl⟩
  have hxL : ∑ k, a k * z k ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K) :=
    sum_mem fun k _ => mul_mem (IntermediateField.algebraMap_mem _
      (⟨a k, rMemGen (ha k)⟩ : gen E.y)) (hIntermediateFieldMembership k)
  have htrImpl : ∀ l, intermediateFieldAdjoin_20 E θ ((∑ k, a k * z k) * z l) = ∑ k, a k * intermediateFieldAdjoin_20 E θ (z k * z l) := fun l => by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    exact sumIdentity_344 E θ a _ (fun k => rMemGen (ha k)) fun k => mul_mem (hIntermediateFieldMembership k) (hIntermediateFieldMembership l)
  rw [aevalIff_40 E hTR hθ hO hIntermediateFieldMembership hD0 hint hx]
  constructor
  · intro h l i
    obtain ⟨c, hc, he⟩ := h (z l) (hzO l) i
    exact ⟨c, hc, by rw [← htrImpl]; exact he⟩
  · intro h w hw i
    obtain ⟨b, hb, rfl⟩ := (sumIdentity_98 hO).mp hw
    choose c hc he using fun l => h l i
    refine ⟨∑ l, b l * c l, sum_mem fun l _ => mul_mem (hb l) (hc l), ?_⟩
    have hsum : intermediateFieldAdjoin_20 E θ ((∑ k, a k * z k) * ∑ l, b l * z l) =
        ∑ l, b l * intermediateFieldAdjoin_20 E θ ((∑ k, a k * z k) * z l) := by
      rw [Finset.mul_sum]
      simp_rw [mul_left_comm _ (b _)]
      exact sumIdentity_344 E θ b _ (fun l => rMemGen (hb l)) fun l => mul_mem hxL (hIntermediateFieldMembership l)
    rw [hsum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [htrImpl, mul_assoc, he l]
    ring


section Span
variable {G : ℕ → ℕ}

open Classical in
def elimInProof_148 {g : ℕ} (t : Fin g → Fin g → E.K) (ddImpl : E.τ → E.K) (d : E.K) :
    (Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ) → E.K :=
  fun q => Sum.elim (fun k => t k q.2.1 * ddImpl q.2.2) (fun p => if p = q.2 then -d else 0) q.1

theorem elimEqInl_6 {g : ℕ} (t : Fin g → Fin g → E.K) (ddImpl : E.τ → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin g × E.τ) → E.K) (l : Fin g) (i : E.τ) :
    ∑ q, a q * elimInProof_148 E t ddImpl d (q, (l, i)) = (∑ k, a (Sum.inl k) * t k l) * ddImpl i - d * a (Sum.inr (l, i)) := by
  classical
  simp only [elimInProof_148, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, mul_assoc]
  ring

theorem sumIdentity_349 {m g : ℕ} (e : Fin m → E.K) (β : Fin m → Fin g → E.K) (t : Fin g → E.K) :
    ∑ k, (∑ r, e r * β r k) * t k = ∑ r, e r * ∑ k, β r k * t k := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem algOfSizeIffSubmodule (hTR : MvPolynomialTraceCondition) (hG : ValuationCondition G) (hS : PairFilterLogUpdateCommData G) (hK : FamCardCondition G) {g : ℕ}
    {z : Fin g → E.K} {D : MvPolynomial E.τ ℤ} {O : Subring E.K} (hz : E.FamImpl g z) (hD : Bounded g D)
    (hD0 : D ≠ 0) (hO : (O : Set E.K) = Submodule.span (subalgebraInProof_16 E.y) (Set.range z))
    (hint : ∀ x ∈ gen (Sum.elim E.y z), IsIntegral (subalgebraInProof_16 E.y) x → aeval E.y D * x ∈ O) :
    ∃ j : Fin (G (G^[8] g)) → E.K, (∀ r, AlgOfSize (G^[13] g) E.y (j r)) ∧
      ∀ x, (x ∈ O ∧ ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
        x ∈ Submodule.span (subalgebraInProof_16 E.y) (Set.range j) := by
  classical
  have phiInProof_4 := hS.1.1
  have hR := hS.1.2.1
  have coeToRingHomInProof_2 := hS.1.2.2.2.2.2.2.2.2.2.2.2
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (sumIdentity_98 hO).mp O.one_mem
      simp at h1
    · exact h
  have hz0Impl := hz.2.2 ⟨0, hg⟩
  have hPowEqAeval : ∀ i, AlgOfSize (G g) E.y (E.y i) := (phiInProof_4 E g _ _ hz0Impl hz0Impl).2.2.2.2.1
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.powLeSize hij le_rfl
  have hτ : Fintype.card E.τ ≤ g := hz.1
  have hy : ∀ n, 1 ≤ n → ∀ i, AlgOfSize (G^[n] g) E.y (E.y i) := fun n hn i =>
    algOfSize (hPowEqAeval i) (hle 1 n hn)
  have hzs : ∀ n l, AlgOfSize (G^[n] g) E.y (z l) := fun n l => algOfSize (hz.2.2 l) (hle 0 n (Nat.zero_le n))
  obtain ⟨θ, hElimCexpEqBy, hθs, hIsAlgebraicIdentity_9, hAevalIdentityIdentity_3, hInlIdentity_31⟩ := coeToRingHomInProof_2 E (G g) E.τ (Fin g) E.y z
    ⟨hτ.trans (hle 0 1 (by norm_num)), hτ.trans (hle 0 1 (by norm_num)), hPowEqAeval⟩
    ⟨hτ.trans (hle 0 1 (by norm_num)), (Fintype.card_fin g).le.trans (hle 0 1 (by norm_num)), hzs 1⟩
    fun l => isAlgebraicIntermediateField E (hz.2.2 l)
  have hθ : IsIntegral (gen E.y) θ := hIsAlgebraicIdentity_9.isIntegral
  have hLsub : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), x ∈ gen (Sum.elim E.y z) := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)).restrictScalars ℚ := hx
    rw [IntermediateField.adjoin_adjoin_left] at hx'
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hx'
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨Sum.inr l, rfl⟩) hElimCexpEqBy
  have hAlgebraMapIdentity_64 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (subalgebraInProof_16 E.y) x →
      aeval E.y D * x ∈ O := fun x hx hxi => hint x (hLsub x hx) hxi
  have mulIdentity_19 : ∀ k l, AlgOfSize (G^[7] g) E.y (intermediateFieldAdjoin_20 E θ (z k * z l)) := fun k l => by
    have h := algOfSize_49 E hG hS hθ (s := G^[2] g) (hg.trans_le (hle 0 2 (by norm_num)))
      (hτ.trans (hle 0 2 (by norm_num))) hθs hAevalIdentityIdentity_3 (mul_mem (hInlIdentity_31 k) (hInlIdentity_31 l))
      (algOfSize (phiInProof_4 E g _ _ (hz.2.2 k) (hz.2.2 l)).2.1 (hle 1 2 (by norm_num)))
    rwa [← Function.iterate_add_apply] at h
  have h2g : 2 * g ≤ G g := by rw [two_mul]; exact hG.add_memInProof (i := 0) le_rfl le_rfl
  have hdd : ∀ i, AlgOfSize (G^[2] g) E.y (aeval E.y (pderiv i D)) := fun i =>
    algOfSizeAeval hR E hPowEqAeval (boundedDegree (boundedDegreeMvPolynomial_5 hD i) h2g)
  have hd : AlgOfSize (G^[2] g) E.y (aeval E.y D) :=
    algOfSizeAeval hR E hPowEqAeval (boundedDegree hD (hle 0 1 (by norm_num)))
  have hFinrankEqLeSelfPow : AlgOfSize (G^[7] g) E.y (aeval E.y D) := algOfSize hd (hle 2 7 (by norm_num))
  have h8Impl : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have hcard1 : Fintype.card (Fin g ⊕ (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.mulLeMax (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.add_memInProof (hle 0 1 (by norm_num)) h1
    exact h2.trans (hle 2 8 (by norm_num))
  have hcard2 : Fintype.card ((Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.mulLeMax (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.add_memInProof (hle 0 1 (by norm_num)) h1
    have h3 : (g + g * Fintype.card E.τ) * (g * Fintype.card E.τ) ≤ G^[3] g :=
      hG.mulLeMax h2 (h1.trans (hle 1 2 (by norm_num)))
    exact h3.trans (hle 3 8 (by norm_num))
  have hfv : E.FamImpl (G^[8] g) (elimInProof_148 E (fun k l => intermediateFieldAdjoin_20 E θ (z k * z l))
      (fun i => aeval E.y (pderiv i D)) (aeval E.y D)) := by
    refine ⟨hτ.trans (hle 0 8 (by norm_num)), hcard2, ?_⟩
    rintro ⟨k | p, l, i⟩
    · rw [← h8Impl]
      exact (phiInProof_4 E (G^[7] g) _ _ (mulIdentity_19 k l) (algOfSize (hdd i) (hle 2 7 (by norm_num)))).2.1
    · simp only [elimInProof_148, Sum.elim_inr]
      rw [← h8Impl]
      split_ifs
      · exact (phiInProof_4 E (G^[7] g) _ _ hFinrankEqLeSelfPow hFinrankEqLeSelfPow).2.2.1
      · simpa using (phiInProof_4 E (G^[7] g) _ _ hFinrankEqLeSelfPow hFinrankEqLeSelfPow).2.2.2.2.2 0 (by simp)
  have hfy : E.FamImpl (G^[8] g) E.y :=
    ⟨hτ.trans (hle 0 8 (by norm_num)), hτ.trans (hle 0 8 (by norm_num)), hy 8 (by norm_num)⟩
  obtain ⟨b, hb, aevalElim_16, hallImpl⟩ := aevalIdentity_198 hK E E.y _ hfy hfv hcard1
  have hβ : ∀ r q, AlgOfSize (G^[10] g) E.y (aeval E.y (b r q)) := fun r q => by
    have h := algOfSizeAeval hR E (g := G^[9] g) (hy 9 (by norm_num))
      (by simpa [Function.iterate_succ_apply'] using hb r q)
    simpa [Function.iterate_succ_apply'] using h
  have hj : ∀ r, AlgOfSize (G^[13] g) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have h := algOfSizeMembership hR E (g := G^[11] g) (fun k => by
      have h' := (phiInProof_4 E (G^[10] g) _ _ (hβ r (Sum.inl k)) (hzs 10 k)).2.1
      simpa [Function.iterate_succ_apply'] using h') (hg.trans_le (hle 0 11 (by norm_num)))
    refine algOfSize h ?_
    rw [Fintype.card_fin, show G^[13] g = G (G^[12] g) from Function.iterate_succ_apply' G 12 g]
    exact hG.1 (hG.add_memInProof le_rfl (hle 0 11 (by norm_num)))
  refine ⟨fun r => ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hj, fun x => ?_⟩
  rw [sumIdentity_332]
  constructor
  · rintro ⟨hxO, hradImpl⟩
    obtain ⟨a, ha, rfl⟩ := (sumIdentity_98 hO).mp hxO
    choose c hc hce using (aevalIff_89 E hTR hθ hO hInlIdentity_31 hD0 hAlgebraMapIdentity_64 a ha).mp hradImpl
    obtain ⟨e, he, hae⟩ := hallImpl (Sum.elim a fun p => c p.1 p.2) (by rintro (k | p) <;> simp [ha, hc])
      (by
        rintro ⟨l, i⟩
        rw [elimEqInl_6]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hce l i]
        ring)
    refine ⟨e, he, ?_⟩
    rw [← sumIdentity_349]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hae (Sum.inl k)
    simp only [Sum.elim_inl] at h
    rw [h]
  · rintro ⟨e, he, rfl⟩
    rw [← sumIdentity_349]
    have ha : ∀ k, ∑ r, e r * aeval E.y (b r (Sum.inl k)) ∈ subalgebraInProof_16 E.y := fun k =>
      sum_mem fun r _ => mul_mem (he r) (aevalMembership_4 _)
    refine ⟨(sumIdentity_98 hO).mpr ⟨_, ha, rfl⟩, (aevalIff_89 E hTR hθ hO hInlIdentity_31 hD0 hAlgebraMapIdentity_64 _ ha).mpr
      fun l i => ⟨∑ r, e r * aeval E.y (b r (Sum.inr (l, i))),
        sum_mem fun r _ => mul_mem (he r) (aevalMembership_4 _), ?_⟩⟩
    have hr : ∀ r, (∑ k, aeval E.y (b r (Sum.inl k)) * intermediateFieldAdjoin_20 E θ (z k * z l)) * aeval E.y (pderiv i D) =
        aeval E.y D * aeval E.y (b r (Sum.inr (l, i))) := fun r => by
      have h := aevalElim_16 r (l, i)
      rw [elimEqInl_6] at h
      linear_combination h
    rw [sumIdentity_349, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, hr r]
    ring

end Span

end Arithmetic.EffectiveAlgebra.Order
