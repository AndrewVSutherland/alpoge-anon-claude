import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

private theorem linearIndependentInProof_3 {K ι : Type} [Field K] [Finite ι]
    (c : ι → ℕ) (v : ι → ι → K) (hd : ∀ i, v i i = 1)
    (ho : ∀ i i', i' ≠ i → v i' i ≠ 0 → c i' < c i) : LinearIndependent K v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices h : ∀ m i, c i = m → g i = 0 from fun i => h _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hs := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [Finset.sum_eq_single i (fun i' _ hNeInProof => ?_) (by simp)] at hs
    · simpa [hd] using hs
    · by_cases hvImpl : v i' i = 0
      · simp [hvImpl]
      · rw [ih (c i') (hi ▸ ho i i' hNeInProof hvImpl) i' rfl, zero_mul]

private theorem phaseGt {A : SubmoduleMaskElimMaskData} {r : ℕ} (s : Fin r → A.idealMvPowerSeries) (T : Finset (Fin r))
    (P : A.PrImpl) : MatrixCondition_2 P fun I I' : {I // I ⊆ T} => phaseInProof s I.1 I'.1 := by
  refine linearIndependentInProof_3 (fun I => I.1.card) _ (fun I => ?_)
    (fun I I' hNeInProof hvImpl => ?_)
  · simp [Matrix.of_apply, phaseInProof]
  · have hsub : I'.1 ⊆ I.1 := by
      by_contra h
      exact hvImpl (by simp only [Matrix.of_apply, phaseInProof, h, ↓reduceIte, map_zero,
        WittVector.zero_coeff])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hNeInProof (Subtype.ext h)⟩)

private def toFunSubset (r : ℕ) : Unit ≃ {I : Finset (Fin r) // I ⊆ ∅} where
  toFun _ := ⟨∅, Finset.Subset.refl _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv I := Subtype.ext (Finset.subset_empty.mp I.2).symm

private def insertInProof_6 {r : ℕ} (a : Fin r) (T : Finset (Fin r)) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} → {I // I ⊆ insert a T}
  | .inl I => ⟨I.1, I.2.trans (Finset.subset_insert a T)⟩
  | .inr I => ⟨insert a I.1, Finset.insert_subset_insert a I.2⟩

private theorem bijectiveInsert {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    Function.Bijective (insertInProof_6 a T) := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  constructor
  · rintro (I | I) (J | J) h <;> simp only [insertInProof_6, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hI I (by rw [h]; exact Finset.mem_insert_self _ _)).elim
    · exact (hI J (by rw [← h]; exact Finset.mem_insert_self _ _)).elim
    · exact congrArg Sum.inr (Subtype.ext (by
        rw [← Finset.erase_insert (hI I), h, Finset.erase_insert (hI J)]))
  · intro K
    by_cases hK : a ∈ K.1
    · exact ⟨.inr ⟨K.1.erase a, Finset.subset_insert_iff.mp K.2⟩,
        Subtype.ext (Finset.insert_erase hK)⟩
    · exact ⟨.inl ⟨K.1, (Finset.subset_insert_iff_of_notMem hK).mp K.2⟩, rfl⟩

private def zModElim {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} ≃ {I // I ⊆ insert a T} :=
  Equiv.ofBijective _ (bijectiveInsert ha)

private theorem phaseIdentity_3 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hJImpl : a ∉ J) :
    phaseInProof s I (insert a J) = s a * phaseInProof s I J := by
  unfold phaseInProof
  by_cases h : I ⊆ J
  · have h' : I ⊆ insert a J := (Finset.subset_insert_iff_of_notMem hI).mpr h
    simp only [h, h', ↓reduceIte, Finset.insert_sdiff_of_notMem _ hI]
    exact Finset.prod_insert fun h'' => hJImpl (Finset.mem_sdiff.mp h'').1
  · have h' : ¬I ⊆ insert a J := mt (Finset.subset_insert_iff_of_notMem hI).mp h
    simp only [h, h', ↓reduceIte, mul_zero]

private theorem phaseIdentity_4 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hJImpl : a ∉ J) :
    phaseInProof s (insert a I) (insert a J) = phaseInProof s I J := by
  simp only [phaseInProof, Finset.insert_subset_insert_iff hI, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem hJImpl]

private theorem phaseEqZero_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hJImpl : a ∉ J) : phaseInProof s (insert a I) J = 0 := by
  have h : ¬insert a I ⊆ J := fun h => hJImpl (h (Finset.mem_insert_self a I))
  simp only [phaseInProof, h, ↓reduceIte]

private theorem phaseEqInl {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {T : Finset (Fin r)} (ha : a ∉ T) (β l : {I // I ⊆ T} ⊕ {I // I ⊆ T}) :
    phaseInProof s (zModElim ha β).1 (zModElim ha l).1 = matrixInProof_31 Sum.inl Sum.inr (fun _ => s a)
      (inlInr_4 (fun I I' : {I // I ⊆ T} => phaseInProof s I.1 I'.1)
        fun I I' : {I // I ⊆ T} => phaseInProof s I.1 I'.1) β l := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  simp only [zModElim, Equiv.ofBijective_apply, matrixInProof_31]
  rcases β with I | I <;> rcases l with J | J <;>
    simp [insertInProof_6, inlInr_4, phaseIdentity_3 s (hI I) (hI J),
      phaseIdentity_4 s (hI I) (hI J), phaseEqZero_2 s (hI J)]

private theorem unfoldInjective (hB : BaseLiftCondition) {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n}
    (hU : L.FieldIdentitySubmatrixCondition) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] (e : 𝒜 ≃ 𝒜') (f : σ ≃ σ')
    {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.idealMvPowerSeries} {o : σ → ℕ} {D : ℝ} {c : ℕ} (h : L.CosSinDistCondition z w o D c)
    {z' : 𝒜' → ℝ} {w' : σ' → 𝒜' → A.idealMvPowerSeries} {o' : σ' → ℕ} (hz : ∀ l, z' (e l) = z l)
    (hw : ∀ α l, w' (f α) (e l) = w α l) (ho : ∀ α, o' (f α) = o α) :
    L.CosSinDistCondition z' w' o' D c := by
  classical
  unfold LiftData.CosSinDistCondition at h ⊢
  have h1 := (((hB L hU).2 z w).2 _ _ c h).2.1 f.symm f.symm.injective
    fun q hq => (hq (f.symm.surjective q.1)).elim
  have h2 := (((hB L hU).2 z (w ∘ f.symm)).2 _ _ c h1).2.2 e z' w' e.injective (funext hz)
    fun α v => (Fintype.sum_equiv e _ _ fun l => ?_).symm
  · have ha' : cardIffValuationIdentity (n := n) o' = fun q => cardIffValuationIdentity o (f.symm q.1, q.2) :=
      funext fun q => by simp only [cardIffValuationIdentity, ← ho, f.apply_symm_apply]
    rw [ha']
    exact h2
  · have := hw (f.symm α) l
    rw [f.apply_symm_apply] at this
    simp [this]

private theorem powBoundInProof_35 (t j : ℕ) :
    (t + 1) ^ (j + 1) + (t + 1) ^ j ≤ (t + 1 + 1) ^ (j + 1) := by
  have h := Nat.pow_le_pow_left (Nat.le_succ (t + 1)) j
  rw [pow_succ, pow_succ]
  nlinarith

private theorem factorialBoundPolynomialIdentityLe (c₀ t k : ℕ) :
    (c₀ + 3) * (t + 1) ^ (k + 1) - 3 + ((c₀ + 3) * (t + 1) ^ k - 3) + 2 + 1 ≤
      (c₀ + 3) * (t + 1 + 1) ^ (k + 1) - 3 := by
  have h := Nat.mul_le_mul_left (c₀ + 3) (powBoundInProof_35 t k)
  have h1 := Nat.one_le_pow k (t + 1) (by omega)
  have h2 : 3 ≤ (c₀ + 3) * (t + 1) ^ k := by nlinarith
  have h3 : 3 ≤ (c₀ + 3) * (t + 1) ^ (k + 1) := by
    have := Nat.one_le_pow (k + 1) (t + 1) (by omega)
    nlinarith
  rw [mul_add] at h
  generalize (c₀ + 3) * (t + 1) ^ (k + 1) = X at h h3 ⊢
  generalize (c₀ + 3) * (t + 1) ^ k = Y at h h2 ⊢
  generalize (c₀ + 3) * (t + 1 + 1) ^ (k + 1) = Z at h ⊢
  omega

private theorem powersetLeCard {r : ℕ} (T : Finset (Fin r)) (j : ℕ) :
    (∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 : ℕ) ≤ (T.card + 1) ^ j := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, zero_le,
      ↓reduceIte, zero_add, one_pow, le_refl]
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have hc : (∑ I ∈ T.powerset, if (insert a I).card ≤ j then 1 else 0 : ℕ) =
        ∑ I ∈ T.powerset, if I.card + 1 ≤ j then 1 else 0 :=
      Finset.sum_congr rfl fun I hI => by
        rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hI h)]
    rw [hc]
    cases j with
    | zero =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ 0 then 1 else 0 : ℕ) = 0 :=
        Finset.sum_eq_zero fun I _ => by simp
      have h1 := ih 0
      rw [pow_zero] at h1 ⊢
      omega
    | succ j =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ j + 1 then 1 else 0 : ℕ) =
          ∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 :=
        Finset.sum_congr rfl fun I _ => by simp only [Nat.add_le_add_iff_right]
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 := powBoundInProof_35 T.card j
      omega

private theorem cardLePow_24 {r n : ℕ} (S : Finset (Fin r)) (j : ℕ) (hS : S.card ≤ r)
    (hj : j ≤ n) : ∑ I : {I // I ⊆ S}, (j - I.1.card) ≤ n * (r + 1) ^ n := by
  have h1 : ∀ I : {I // I ⊆ S}, j - I.1.card ≤ j * (if I.1.card ≤ j then 1 else 0) :=
    fun I => by split_ifs with h <;> omega
  calc ∑ I : {I // I ⊆ S}, (j - I.1.card)
      ≤ ∑ I : {I // I ⊆ S}, j * (if I.1.card ≤ j then 1 else 0) :=
        Finset.sum_le_sum fun I _ => h1 I
    _ = j * ∑ I ∈ S.powerset, (if I.card ≤ j then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_subtype S.powerset fun _ => Finset.mem_powerset]
    _ ≤ j * (S.card + 1) ^ j := Nat.mul_le_mul_left _ (powersetLeCard S j)
    _ ≤ n * (r + 1) ^ n := Nat.mul_le_mul hj
        ((Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) hj))

private theorem cardIdentity_194 {r : ℕ} (S : Finset (Fin r)) :
    Fintype.card {I // I ⊆ S} = 2 ^ S.card := by
  rw [Fintype.card_of_subtype S.powerset fun _ => Finset.mem_powerset, Finset.card_powerset]

private theorem finsuppLeCard {n c₀ P U : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (h : 100 * n ^ 2 * (c₀ + 1) * P ≤ U) : 8 * (n * P) + 12 + 2 * ((c₀ + 3) * P) ≤ U := by
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have h1 : n * P ≤ n ^ 2 * (c₀ + 1) * P := by
    have : n ≤ n ^ 2 * (c₀ + 1) := hn2.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.mul_le_mul_right _ this
  have h2 : (c₀ + 1) * P ≤ n ^ 2 * (c₀ + 1) * P := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 1 ≤ (c₀ + 1) * P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : (c₀ + 3) * P ≤ 3 * ((c₀ + 1) * P) := by nlinarith
  rw [mul_assoc, mul_assoc] at h
  rw [mul_assoc] at h1 h2
  omega

private theorem addBound_228 {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n} (hU : L.FieldIdentitySubmatrixCondition) {H T : ℝ}
    {G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignIdentityWittVectorCondition L G c₀) : G.r + 1 ≤ L.U := by
  have h := hF.count.2
  have hn : n ≠ 0 := (hU.arithmeticAllDegreesFormLe.2.1).ne'
  have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn _
  have h2 : 1 ≤ 100 * n ^ 2 * (c₀ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc G.r + 1 ≤ (G.r + 1) ^ n := h1
    _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ h2
    _ ≤ L.U := h

private theorem smallBound {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n} (hU : L.FieldIdentitySubmatrixCondition) {H T : ℝ}
    {G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignIdentityWittVectorCondition L G c₀) {m : ℕ} (hm : m ≤ G.r) :
    L.x ≤ L.J - (G.ℓ + 4 * L.x) * m ∧ L.J - (G.ℓ + 4 * L.x) * m ≤ L.J := by
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have hxU : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have hH : 1 ≤ L.H := hU.size.2.2.1
  have pointsInProof_13 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have := hU.size.1
    have : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hxJ : 4 * L.U * L.x ≤ 3 / 4 * L.J := by
    have h1 : (L.U : ℝ) ^ 2 * L.x ≤ (L.U : ℝ) ^ 36 * L.x := mul_le_mul_of_nonneg_right pointsInProof_13 hx0
    have h2 : 100 * L.U * L.x ≤ (L.U : ℝ) ^ 2 * L.x := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSigma (by linarith)) hx0
    nlinarith
  have hℓ := G.weight
  have hSizeIdentity := hF.size.1
  have hm' : (m : ℝ) ≤ G.r := by exact_mod_cast hm
  have hr : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast addBound_228 hU hF
  have h1 : G.ℓ * m ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hm' hℓ.1
  have h2 : L.x * m ≤ L.x * G.r := mul_le_mul_of_nonneg_left hm' hx0
  have h3 : L.x * (G.r + 1) ≤ L.x * L.U := mul_le_mul_of_nonneg_left hr hx0
  have h4 : 0 ≤ (G.ℓ + 4 * L.x) * m := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  constructor <;> nlinarith

private theorem submoduleIdentityBound {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n} (hU : L.FieldIdentitySubmatrixCondition) {H T : ℝ}
    {G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignIdentityWittVectorCondition L G c₀) {i : ℕ}
    {I : Finset (Fin G.r)} (h : i + I.card ≤ G.r) :
    L.x ≤ submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ∧
      submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ≤ L.J := by
  have e : submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I =
      L.J - (G.ℓ + 4 * L.x) * ((i + I.card : ℕ) : ℝ) := by
    unfold submoduleIdentity
    push_cast
    ring
  rw [e]
  exact smallBound hU hF h

private theorem addLeTop_2 {ι : Type} [Fintype ι] (o : ι → ℕ) (z : ι → ℝ) (J : ℝ)
    (h0 : ∀ l, 0 ≤ z l) (hJImpl : ∀ l, z l ≤ J) :
    0 ≤ ∑ l, (o l : ℝ) * z l ∧ ∑ l, (o l : ℝ) * z l ≤ J * ((∑ l, o l : ℕ) : ℝ) := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (h0 l), ?_⟩
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by
    rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (hJImpl l) (Nat.cast_nonneg _)

private theorem lamBound_60 {κ lam J U D M c : ℝ} (hκ : κ ≤ 2 / 5 * lam ^ 2) (hJImpl : 0 ≤ J)
    (hU : 0 < U) (hD0 : 0 ≤ D) (hD : D ≤ J * (2 * M)) (hc : c ≤ U) (hM : 8 / 5 * M + 2 ≤ U) :
    2 * (κ * D + c * (lam ^ 2 * J / U)) ≤ U * lam ^ 2 * J := by
  have hΛ : 0 ≤ lam ^ 2 * J := mul_nonneg (sq_nonneg _) hJImpl
  have h1 : κ * D ≤ 2 / 5 * lam ^ 2 * (J * (2 * M)) :=
    mul_le_mul hκ hD hD0 (by positivity)
  have h2 : c * (lam ^ 2 * J / U) ≤ lam ^ 2 * J := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hM hΛ
  nlinarith

theorem sizeCastNonneg : CardConditionHeightTransferCondition_4 := by
  intro hB hO hM hSp hSB A n L hU H T G c₀ hF S
  have hx0 : 0 ≤ L.x := by linarith [hU.size.2.2.2, (show (0 : ℝ) ≤ L.U from Nat.cast_nonneg _)]
  have hJ0Impl : 0 ≤ L.J := by
    have := (smallBound hU hF (Nat.zero_le G.r)).1
    rw [Nat.cast_zero, mul_zero, sub_zero] at this
    linarith
  induction S using Finset.induction_on with
  | empty =>
    intro i j hi hj
    have hi' : i ≤ G.r := by simpa using hi
    have h1 := hF.base.2 i hi' j hj
    have hc : (c₀ + 3) * ((∅ : Finset (Fin G.r)).card + 1) ^ j - 3 = c₀ := by simp
    have hD : ∑ I : {I // I ⊆ (∅ : Finset (Fin G.r))}, ((j - I.1.card : ℕ) : ℝ) *
        submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1 =
        j * (L.J - (G.ℓ + 4 * L.x) * i) := by
      rw [← (toFunSubset G.r).sum_comp]
      simp [toFunSubset, submoduleIdentity]
    rw [hc, hD]
    exact unfoldInjective hB hU (toFunSubset G.r) (toFunSubset G.r) h1
      (fun _ => by simp [toFunSubset, submoduleIdentity])
      (fun _ _ => by simp [toFunSubset, phaseInProof]) fun _ => by simp [toFunSubset]
  | insert a S ha ih =>
    intro i j hi hj
    have hct : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hct] at hi ⊢
    rcases j with _ | k
    · have h0 := hSB L hU
        (fun I : {I // I ⊆ insert a S} => submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
        (fun I I' : {I // I ⊆ insert a S} => phaseInProof G.s I.1 I'.1) 0 0 0
      have h1 := (h0.2 (h0.1 fun P => phaseGt G.s _ P)).1 0
        ((c₀ + 3) * (S.card + 1 + 1) ^ 0 - 3) le_rfl (Nat.zero_le _)
      simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
      exact h1
    · have hX := ih i (k + 1) (by omega) hj
      have hY := ih (i + 1) k (by omega) (by omega)
      set realInProof_2 := fun I : {I // I ⊆ S} =>
        submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * (i : ℕ)) (G.ℓ + 4 * L.x) I.1 with maxNonnegative_9
      set hLeSupOfLeLeftIdentity := fun I : {I // I ⊆ S} =>
        submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * ((i + 1 : ℕ) : ℝ)) (G.ℓ + 4 * L.x) I.1 with hMap_293
      set hAsIdealIdentity := fun I I' : {I // I ⊆ S} => phaseInProof G.s I.1 I'.1 with hwS
      set hImageMonoIdentity := fun I : {I // I ⊆ S} => k + 1 - I.1.card with hPrimrecSuccEqZero_7
      set hRatFuncIdentity := fun I : {I // I ⊆ S} => k - I.1.card with hAboveEqAboveBound
      set hElimIdentity_18 := ∑ I : {I // I ⊆ S}, ((k + 1 - I.1.card : ℕ) : ℝ) * realInProof_2 I with hDX
      set IdealBindTheory := ∑ I : {I // I ⊆ S}, ((k - I.1.card : ℕ) : ℝ) * hLeSupOfLeLeftIdentity I with hPowEqLtTwoPowSelf_2
      set mvPolynomialBound_4 := (c₀ + 3) * (S.card + 1) ^ (k + 1) - 3 with hcXImpl
      set ratFunc_6 := (c₀ + 3) * (S.card + 1) ^ k - 3 with hcY
      have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hN := finsuppLeCard hU.arithmeticAllDegreesFormLe.2.1 hP1 hF.count.2
      have hSumMemSupport : ∑ I, hImageMonoIdentity I ≤ n * (G.r + 1) ^ n := cardLePow_24 S (k + 1) (by omega) hj
      have hsY : ∑ I, hRatFuncIdentity I ≤ n * (G.r + 1) ^ n := cardLePow_24 S k (by omega) (by omega)
      have hNLeAdd : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ hP1
      have hpX : (S.card + 1) ^ (k + 1) ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hj)
      have hSubLeMul : (S.card + 1) ^ k ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hPowIdentity_734 : mvPolynomialBound_4 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hpX)
      have hRatFuncIdentity_4 : ratFunc_6 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hSubLeMul)
      have hcard : Fintype.card {I // I ⊆ S} ≤ 2 ^ G.r := by
        rw [cardIdentity_194]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hNBound_5 := hF.count.1
      have hRealIdentity_12 : ∀ I, L.x ≤ realInProof_2 I ∧ realInProof_2 I ≤ L.J := fun I =>
        submoduleIdentityBound hU hF (by have := Finset.card_le_card I.2; omega)
      have hPowerset : ∀ I, L.x ≤ hLeSupOfLeLeftIdentity I ∧ hLeSupOfLeLeftIdentity I ≤ L.J := fun I =>
        submoduleIdentityBound hU hF (by have := Finset.card_le_card I.2; omega)
      have hSumIdentity_66 : 0 ≤ hElimIdentity_18 ∧ hElimIdentity_18 ≤ L.J * ((∑ I, hImageMonoIdentity I : ℕ) : ℝ) :=
        addLeTop_2 hImageMonoIdentity realInProof_2 L.J (fun I => hx0.trans (hRealIdentity_12 I).1) fun I => (hRealIdentity_12 I).2
      have hSumIdentity_88 : 0 ≤ IdealBindTheory ∧ IdealBindTheory ≤ L.J * ((∑ I, hRatFuncIdentity I : ℕ) : ℝ) :=
        addLeTop_2 hRatFuncIdentity hLeSupOfLeLeftIdentity L.J (fun I => hx0.trans (hPowerset I).1) fun I => (hPowerset I).2
      have hSumEqBy_10 : ((∑ I, hImageMonoIdentity I : ℕ) : ℝ) + ((∑ I, hRatFuncIdentity I : ℕ) : ℝ) ≤ 2 * (n * (G.r + 1) ^ n : ℕ) := by
        have : ∑ I, hImageMonoIdentity I + ∑ I, hRatFuncIdentity I ≤ 2 * (n * (G.r + 1) ^ n) := by omega
        exact_mod_cast this
      have hD : hElimIdentity_18 + IdealBindTheory ≤ L.J * (2 * (n * (G.r + 1) ^ n : ℕ)) := by nlinarith
      have unitInProof_4 : (8 * (n * (G.r + 1) ^ n) + 12 : ℕ) ≤ (L.U : ℝ) := by
        exact_mod_cast (show 8 * (n * (G.r + 1) ^ n) + 12 ≤ L.U by omega)
      have hU0Impl : (0 : ℝ) < L.U := by exact_mod_cast (show 0 < L.U by omega)
      push_cast at unitInProof_4
      have epInProof_3 : L.SubringLamCondition (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity) (cardIffValuationIdentity (Sum.elim hImageMonoIdentity hRatFuncIdentity))
          (L.S.κ * (hElimIdentity_18 + IdealBindTheory) + ((mvPolynomialBound_4 + ratFunc_6 + 1 : ℕ) : ℝ) * L.logInProof) (mvPolynomialBound_4 + ratFunc_6) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hRealIdentity_12 I).1
          · exact (hPowerset I).1
        · have h := (hO L.S (Sum.elim hImageMonoIdentity hRatFuncIdentity) (by rintro (I | I) <;> simp [hPrimrecSuccEqZero_7, hAboveEqAboveBound] <;> omega)).2.1
          rw [Fintype.sum_sum_type] at h
          refine h.trans ?_
          exact_mod_cast (show ∑ I, hImageMonoIdentity I + ∑ I, hRatFuncIdentity I ≤ L.U by omega)
        · unfold LiftData.logInProof LiftData.top
          have hc : ((mvPolynomialBound_4 + ratFunc_6 + 1 : ℕ) : ℝ) ≤ L.U := by
            exact_mod_cast (show mvPolynomialBound_4 + ratFunc_6 + 1 ≤ L.U by omega)
          exact lamBound_60 hU.lam.2.2 hJ0Impl hU0Impl (add_nonneg hSumIdentity_66.1 hSumIdentity_88.1) hD hc
            (by push_cast; linarith)
        · omega
      have hclosedInProof := ((hSB L hU realInProof_2 hAsIdealIdentity hImageMonoIdentity hElimIdentity_18 mvPolynomialBound_4).2 hX).2.2.2.2.2 hLeSupOfLeLeftIdentity hAsIdealIdentity hRatFuncIdentity IdealBindTheory ratFunc_6 epInProof_3 hY
      have invLeInv : L.ParWidthFactorialBoundTestData (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity) (Sum.elim hImageMonoIdentity hRatFuncIdentity) (hElimIdentity_18 + IdealBindTheory) (mvPolynomialBound_4 + ratFunc_6 + 2) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hRealIdentity_12 I).1
          · exact (hPowerset I).1
        · rintro (I | I) <;> simp [hPrimrecSuccEqZero_7, hAboveEqAboveBound] <;> omega
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          omega
        · rw [abs_of_nonneg (add_nonneg hSumIdentity_66.1 hSumIdentity_88.1)]
          have := mul_le_mul_of_nonneg_right
            (show (8 * (n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U by push_cast; linarith) hJ0Impl
          push_cast at hD this
          nlinarith
        · omega
      have hPl : InjectiveElimCondition (Sum.inl : {I // I ⊆ S} → _) Sum.inr (Sum.elim hImageMonoIdentity hRatFuncIdentity) :=
        ⟨by rw [Sum.elim_inl_inr]; exact Function.injective_id,
          fun β => by simp only [Sum.elim_inl, Sum.elim_inr, hPrimrecSuccEqZero_7, hAboveEqAboveBound]; omega⟩
      have hZInProof : L.MatrixAlgCondition (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity) (inlInr_4 hAsIdealIdentity hAsIdealIdentity) Sum.inl Sum.inr (G.ℓ + 2 * L.x) :=
        hM L hU realInProof_2 hLeSupOfLeLeftIdentity hAsIdealIdentity hAsIdealIdentity id id (G.ℓ + 2 * L.x) (by omega) fun N hN b =>
          ⟨fun l => if l = b then N else 0, fun l => by
            by_cases hl : l = b
            · subst hl
              simp only [↓reduceIte]
              calc |(N : ℝ)| * Real.exp (hLeSupOfLeLeftIdentity l + 2 * L.x)
                  ≤ Real.exp (G.ℓ + 2 * L.x) * Real.exp (hLeSupOfLeLeftIdentity l + 2 * L.x) :=
                    mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
                _ = Real.exp (realInProof_2 l) := by
                    rw [← Real.exp_add]
                    congr 1
                    simp only [maxNonnegative_9, hMap_293, submoduleIdentity]
                    push_cast
                    ring
            · simp [hl, (Real.exp_pos _).le], fun α => by simp [natDegreeIdentity, hwS, mul_comm]⟩
      have hlh : varLocalHeight (G.s a) ≤ G.ℓ := by
        unfold varLocalHeight
        rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
        exact max_le (Real.one_le_exp G.weight.1) (G.normLeHeight a)
      have hOneIdentity_12 : G.ℓ + 2 * L.x ≤ 2 * L.J := by
        have hr1 : (1 : ℝ) ≤ G.r := by exact_mod_cast Fin.pos a
        have h1 : G.ℓ ≤ G.ℓ * G.r := le_mul_of_one_le_right G.weight.1 hr1
        have h2 := (smallBound hU hF (le_refl G.r)).1
        have h3 : G.ℓ + 4 * L.x ≤ (G.ℓ + 4 * L.x) * G.r :=
          le_mul_of_one_le_right (by linarith [G.weight.1]) hr1
        linarith [G.weight.2, hF.size.1]
      have hElimIdentity_46 := hSp L hU (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity) (inlInr_4 hAsIdealIdentity hAsIdealIdentity) (Sum.elim hImageMonoIdentity hRatFuncIdentity) Sum.inl Sum.inr
        (G.s a) (G.ℓ + 2 * L.x) (hElimIdentity_18 + IdealBindTheory) (mvPolynomialBound_4 + ratFunc_6 + 2) invLeInv hPl hZInProof (by linarith) hOneIdentity_12
        (fun v hvImpl => G.off a v (by exact_mod_cast hvImpl)) hclosedInProof
      have hmono := ((hSB L hU _ _ _ _ _).2 hElimIdentity_46).1 (hElimIdentity_18 + IdealBindTheory)
        ((c₀ + 3) * (S.card + 1 + 1) ^ (k + 1) - 3) le_rfl (factorialBoundPolynomialIdentityLe c₀ S.card k)
      have hI : ∀ I : {I // I ⊆ S}, (insert a I.1).card = I.1.card + 1 := fun I =>
        Finset.card_insert_of_notMem fun h => ha (I.2 h)
      have hz : ∀ l, submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) (zModElim ha l).1 =
          Sum.elim realInProof_2 hLeSupOfLeLeftIdentity l := by
        rintro (I | I)
        · rfl
        · simp only [zModElim, Equiv.ofBijective_apply, insertInProof_6, Sum.elim_inr, hMap_293,
            submoduleIdentity, hI]
          push_cast
          ring
      have ho : ∀ β, k + 1 - (zModElim ha β).1.card = Sum.elim hImageMonoIdentity hRatFuncIdentity β := by
        rintro (I | I)
        · rfl
        · simp only [zModElim, Equiv.ofBijective_apply, insertInProof_6, Sum.elim_inr, hAboveEqAboveBound, hI]
          omega
      have hbalanced : ∑ K : {I // I ⊆ insert a S}, ((k + 1 - K.1.card : ℕ) : ℝ) *
          submoduleIdentity (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) K.1 = hElimIdentity_18 + IdealBindTheory := by
        rw [← (zModElim ha).sum_comp]
        simp_rw [ho, hz]
        rw [Fintype.sum_sum_type]
        rfl
      rw [hbalanced]
      exact unfoldInjective hB hU (zModElim ha) (zModElim ha) hmono hz
        (fun β l => phaseEqInl G.s ha β l) ho

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
