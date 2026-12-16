import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace neZeroIffExists

theorem withZeroNeZeroIffExistsLt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (subgroupZMod_3 : primrecSucc x = primrecSucc y) (h : x < y) : logLeNatAbs x < logLeNatAbs y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at subgroupZMod_3 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem xLtY {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem aEqB_16 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc x = primrecSucc y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem powLePowLeftSuccLeSuccLe {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem primrecSuccEqZero_32 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [primrecSucc]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity h0 h1, hx, hy, add_zero]

theorem primrecSuccEqZero_127 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem charZeroInProof_9 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem w2Impl {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have := charZeroInProof_9 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply aEqB_16 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.hPrimrecSuccEqZero, e, S.const]

theorem primrecSuccIdentity_206 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  constructor <;> simp [logLeNatAbs, primrecSucc] <;> rfl

theorem oneStrictBound_50 {γ : Γ} (h : logLeNatAbs γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · exact xLtY one_ne_zero (by rw [primrecSuccIdentity_206.1]; exact h) h0

theorem oneBound_383 {γ : Γ} (hl : logLeNatAbs γ ≤ 0) (ho : primrecSucc γ = 0) : γ ≤ 1 := by
  rcases hl.lt_or_eq with h | h
  · exact (oneStrictBound_50 h).le
  · by_cases h0 : γ = 0
    · rw [h0]; exact zero_le
    · exact (aEqB_16 h0 one_ne_zero (h.trans primrecSuccIdentity_206.1.symm)
        (ho.trans primrecSuccIdentity_206.2.symm)).le

theorem valueNonpos_26 {γ : Γ} (h0 : γ ≠ 0) (h : γ ≤ 1) : logLeNatAbs γ ≤ 0 :=
  (powLePowLeftSuccLeSuccLe h0 h).trans primrecSuccIdentity_206.1.le

theorem oneStrictBound_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g : F} (h : S.finsuppStrictBound g < 1) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_lt_one
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply oneStrictBound_50
  rw [S.size]
  exact (withZeroNeZeroIffExistsLt h0 one_ne_zero ((S.hPrimrecSuccEqZero g).trans primrecSuccIdentity_206.2.symm) h).trans_eq
    primrecSuccIdentity_206.1

theorem oneBound_468 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g : F} (h : S.w d g ≤ 1) :
    S.finsuppStrictBound g ≤ 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply oneBound_383 _ (S.hPrimrecSuccEqZero g)
  rw [← S.size d]
  exact valueNonpos_26 ((Valuation.ne_zero_iff _).mpr hg) h

theorem algebraMapLeOne_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : K)
    (h : S.finsuppStrictBound (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) ≤ 1 := by
  by_cases hg : algebraMap K F c = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply oneBound_383 _ (S.const d c)
  rw [S.size d]
  exact valueNonpos_26 ((Valuation.ne_zero_iff _).mpr hg) h

theorem oneBound_416 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {g : F} (hg : S.finsuppStrictBound g ≤ 1) (c : K)
    (hc : S.finsuppStrictBound (g - algebraMap K F c) < 1) (d : S.Dir) : S.w d g ≤ 1 := by
  have h1 : S.finsuppStrictBound (algebraMap K F c) ≤ 1 := by
    have := Valuation.map_sub S.finsuppStrictBound g (g - algebraMap K F c)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hg hc.le)
  have h2 := Valuation.map_add (S.w d) (algebraMap K F c) (g - algebraMap K F c)
  rw [add_sub_cancel] at h2
  exact h2.trans (max_le (algebraMapLeOne_41 S d c h1) (oneStrictBound_31 S d hc).le)

theorem iffValuationNeZeroIff_5 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have hvImpl : v y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [Valuation.map_div]
  exact div_le_one₀ (zero_lt_iff.mpr hvImpl)

theorem getMemUnivImage_3 {F : Type} [Field F] {L : List F} (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ univImage 200 L := by
  refine ⟨fun m => if m = p then 1 else if m = q then -1 else 0, fun m => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.prod_eq_mul p q hpq]
    · simp [hpq.symm, div_eq_mul_inv]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp

theorem getIdentity_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    ∃ h : k.val + 1 < (FourTermEighthPowers.rangeEqTop D δ a ζ).length,
      (FourTermEighthPowers.rangeEqTop D δ a ζ).get ⟨k.val + 1, h⟩ = a k := by
  have hl : 5 ≤ (FourTermEighthPowers.rangeEqTop D δ a ζ).length := by
    simp [FourTermEighthPowers.rangeEqTop]
  refine ⟨by omega, ?_⟩
  fin_cases k <;> simp [FourTermEighthPowers.rangeEqTop]

theorem getIdentityCondInrMem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {k i : Fin 4} (h : k ≠ i) :
    a k / a i ∈ FourTermEighthPowers.algebraMapIff D δ a ζ := by
  obtain ⟨hk, algebraMapIdentity_6⟩ := getIdentity_3 D δ a ζ k
  obtain ⟨hi, condInr⟩ := getIdentity_3 D δ a ζ i
  rw [← algebraMapIdentity_6, ← condInr]
  exact getMemUnivImage_3 _ _ fun e => h (Fin.ext (by have := Fin.mk.inj_iff.mp e; omega))

theorem valueNeZero_504 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {a : Fin 4 → F} (ha : FourTermEighthPowers.SubMatrixRelEqCases D a) {i j : Fin 4} (hij : i ≠ j) :
    D (a i / a j) ≠ 0 := by
  intro h0
  apply ha.atTopAlgebraMap i j hij
  have e : a i = a i / a j * a j := (div_mul_cancel₀ _ (ha.ne j)).symm
  have hD : D (a i) = a i / a j * D (a j) := by
    conv_lhs => rw [e]
    rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
  rw [coordinateWronskian, hD, show a j * (a i / a j * D (a j)) = a i * D (a j) by
    field_simp [ha.ne j], sub_self]

theorem oneBound_438 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hNeInProof : ∀ k, a k ≠ 0)
    (hS : ¬ MatrixAlgCondition S a) {i : Fin 4} (hi : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) (d : S.Dir) (k : Fin 4) :
    S.w d (a k / a i) ≤ 1 := by
  simp only [MatrixAlgCondition, not_exists, not_and, not_forall, not_not] at hS
  obtain ⟨c, hc⟩ := hS i k hi
  refine oneBound_416 S ?_ c hc d
  rw [iffValuationNeZeroIff_5 _ (hNeInProof i), hi]
  exact Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ k)

theorem lenEdgeEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => FourTermEighthPowers.algebraMapIff D δ a ζ) (hNeInProof : ∀ k, a k ≠ 0) (x y : C.V)
    (d : (C.S x).Dir) (d' : (C.S y).Dir) (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) (hx : ¬ MatrixAlgCondition (C.S x) a)
    {i : Fin 4} (hi : (C.S x).finsuppStrictBound (a i) = maxCoordinateValuation (C.S x).finsuppStrictBound a) :
    (C.S y).finsuppStrictBound (a i) = maxCoordinateValuation (C.S y).finsuppStrictBound a := by
  obtain ⟨-, len, -, hg⟩ := C.edge _ _ he
  have hk : ∀ k, (C.S y).finsuppStrictBound (a k) ≤ (C.S y).finsuppStrictBound (a i) := by
    intro k
    rw [← iffValuationNeZeroIff_5 _ (hNeInProof i)]
    by_cases hki : k = i
    · rw [hki, div_self (hNeInProof i), Valuation.map_one]
    apply oneBound_468 (C.S y) d'
    exact ((hg _ (getIdentityCondInrMem D _ a ζ hki)).2.2).mp
      (oneBound_438 (C.S x) a hNeInProof hx hi d k)
  apply le_antisymm (Finset.le_sup (f := fun k => (C.S y).finsuppStrictBound (a k)) (Finset.mem_univ i))
  exact Finset.sup_le fun k _ => hk k

theorem existsNotExistsExistsMemEqSup {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) {B : Set F} (C : Complex 2 K F D B fun δ => algebraMapIff D δ a ζ)
    (hC : Core C) (ha : SubMatrixRelEqCases D a) (hB : algebraMapIdentity D a ⊆ B) : ∃ x, MatrixAlgCondition (C.S x) a := by
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (C.S C.root).finsuppStrictBound (a k)
  have hP : ∀ x, (C.S x).finsuppStrictBound (a i) = maxCoordinateValuation (C.S x).finsuppStrictBound a := by
    intro x
    have hcx := C.conn x
    induction hcx with
    | refl => exact hi.symm
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact lenEdgeEq a ζ C ha.ne _ _ d d' he (hno _) ih
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, d, hlt⟩ := hC.full (a i) (hB ⟨i, i, Or.inl rfl⟩) (a j) (hB ⟨j, j, Or.inl rfl⟩)
    (valueNeZero_504 ha hj.symm)
  have hle := oneBound_438 (C.S x) a ha.ne (hno x) (hP x) d j
  rw [iffValuationNeZeroIff_5 _ (ha.ne i)] at hle
  exact absurd hlt (not_lt.mpr hle)

theorem primrecSuccIdentity_198 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = -primrecSucc x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem primrecSuccEqZero_89 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine primrecSuccEqZero_32 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity_198 h1, hy, neg_zero]

theorem primrecSuccEqZero_80 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [primrecSucc]
    rfl
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_32 ih hx

theorem primrecSuccEqZero_8 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, primrecSucc (f i) = 0) : primrecSucc (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show primrecSucc ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [primrecSucc]
  | insert b s hb ih => rw [Finset.sup_insert]; exact primrecSuccEqZero_127 (h b) ih

theorem primrecSuccIdentity_150 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : ∀ g, primrecSucc (w g) = 0)
    (a : Fin 4 → F) :
    primrecSucc (maxNonnegative_3 D w δ a) = 0 ∧ primrecSucc (maxNonnegativeNonnegative D w δ a) = 0 ∧ primrecSucc (univSup_4 D w δ a) = 0 ∧
      primrecSucc (firstWronskianRatio D w a) = 0 ∧ primrecSucc (maxWronskianRatio D w a) = 0 ∧ primrecSucc (scaledMinorValuationRatio D w δ a 2) = 0 ∧
      primrecSucc (maxScaledMinorRatio D w δ a) = 0 := by
  have hA : ∀ b : Fin 4 → F, primrecSucc (maxCoordinateValuation w b) = 0 := fun b =>
    primrecSuccEqZero_8 _ _ fun i => hw _
  have hep : ∀ b : Fin 4 → F, primrecSucc (maxWronskianRatio D w b) = 0 := fun b =>
    primrecSuccEqZero_89 (primrecSuccEqZero_8 _ _ fun q => hw _) (primrecSuccEqZero_80 (hA b) _)
  have hnn : primrecSucc (pairedWronskianRatio D w a) = 0 :=
    primrecSuccEqZero_89 (primrecSuccEqZero_127 (hw _) (hw _)) (primrecSuccEqZero_80 (hA a) _)
  have hem : primrecSucc (firstPairValuationRatio w a) = 0 := primrecSuccEqZero_89 (primrecSuccEqZero_127 (hw _) (hw _)) (hA a)
  have hnb : primrecSucc (eighthPowerGapRatio w a) = 0 := primrecSuccEqZero_89 (hw _) (primrecSuccEqZero_80 (hA a) _)
  have hmn : ∀ k, primrecSucc (scaledMinorValuationRatio D w δ a k) = 0 := fun k =>
    primrecSuccEqZero_89 (hw _) (primrecSuccEqZero_80 (hA a) _)
  have hjm : primrecSucc (maxScaledMinorRatio D w δ a) = 0 := primrecSuccEqZero_8 _ _ hmn
  have hpos : primrecSucc (weightedWronskianRatio D w a) = 0 := by
    unfold weightedWronskianRatio
    refine primrecSuccEqZero_89 (primrecSuccEqZero_32 (primrecSuccEqZero_80 (hep a) _)
      (primrecSuccEqZero_80 hnb _)) (primrecSuccEqZero_32 (primrecSuccEqZero_80 hem _) (primrecSuccEqZero_127 hnb ?_))
    exact primrecSuccEqZero_32 (hw _) (primrecSuccEqZero_80 hem _)
  have hz2 : primrecSucc (maxNonnegative_3 D w δ a) = 0 := by
    unfold maxNonnegative_3
    refine primrecSuccEqZero_127 (primrecSuccEqZero_127 (primrecSuccEqZero_80 (primrecSuccEqZero_32 hnn (hep a)) _) hpos) ?_
    split_ifs
    · exact primrecSuccEqZero_80 (hw _) _
    · simp [primrecSucc]
  have hnuImpl : ∀ b : Fin 4 → F, primrecSucc (derivativeInProof_2 D w δ b) = 0 := fun b => by
    unfold derivativeInProof_2
    refine primrecSuccEqZero_32 (hA b) ?_
    split_ifs <;> exact hw _
  have algebraMapInProof_177 : primrecSucc (univSup_4 D w δ a) = 0 := primrecSuccEqZero_8 _ _ fun k => hnuImpl _
  refine ⟨hz2, ?_, algebraMapInProof_177, primrecSuccEqZero_89 (hw _) (primrecSuccEqZero_80 (hA a) _), hep a,
    hmn 2, hjm⟩
  unfold maxNonnegativeNonnegative
  split_ifs
  · exact primrecSuccEqZero_32 hnn (hep a)
  · exact algebraMapInProof_177

theorem primrecSuccIdentity_115 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hw : ∀ g, primrecSucc (w g) = 0) :
    primrecSucc (xi2 D w δ a ζ) = 0 ∧ primrecSucc (padicIntIffValuation D w δ a ζ) = 0 := by
  have P := primrecSuccIdentity_150 D w δ hw
  constructor
  · unfold xi2
    split_ifs with h1 h2
    · exact (P _).1
    · exact primrecSuccEqZero_80 (primrecSuccEqZero_127 (primrecSuccEqZero_32 (P _).2.2.2.1 (P a).2.2.2.2.1)
        (primrecSuccEqZero_80 (P _).2.2.2.2.2.1 _)) _
    · exact primrecSuccEqZero_80 (primrecSuccEqZero_127 (P a).2.2.2.2.1 (P a).2.2.2.2.2.2) _
  · unfold padicIntIffValuation
    split_ifs with h1 h2
    · exact (P _).2.1
    · exact (P _).2.2.1
    · exact (P a).2.2.1

theorem xLeY_18 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc y ≤ primrecSucc x) : x ≤ y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff.mpr (Or.inr ⟨hl, by omega⟩)

theorem pairIdentityBound_9 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (pairIdentity : C.V → Γ)
    (fd : ∀ x, (C.S x).Dir → Γ) (h0 : ∀ x, pairIdentity x ≠ 0 ∧ primrecSucc (pairIdentity x) = 0)
    (hd : ∀ x d, fd x d ≠ 0 ∧ logLeNatAbs (fd x d) = logLeNatAbs (pairIdentity x))
    (he : ∀ e e' : (Σ x, (C.S x).Dir), C.Edge e e' → primrecSucc (fd e.1 e.2) < 0 →
      logLeNatAbs (fd e.1 e.2) < logLeNatAbs (fd e'.1 e'.2))
    (hn : ∀ x d, (∀ e', ¬ C.Edge ⟨x, d⟩ e') → 0 ≤ primrecSucc (fd x d)) :
    ∃ x₀, ∀ x, pairIdentity x ≤ pairIdentity x₀ ∧ ∀ d, fd x d ≤ pairIdentity x₀ := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x => logLeNatAbs (pairIdentity x))
  have rEqZero : ∀ x, pairIdentity x ≤ pairIdentity x₀ := by
    intro x
    rcases (hx₀ x).lt_or_eq with h | h
    · exact (xLtY (h0 x₀).1 h (h0 x).1).le
    · exact (aEqB_16 (h0 x).1 (h0 x₀).1 h (by rw [(h0 x).2, (h0 x₀).2])).le
  refine ⟨x₀, fun x => ⟨rEqZero x, fun d => ?_⟩⟩
  have hle : logLeNatAbs (fd x d) ≤ logLeNatAbs (pairIdentity x₀) := by rw [(hd x d).2]; exact hx₀ x
  rcases hle.lt_or_eq with h | h
  · exact (xLtY (h0 x₀).1 h (hd x d).1).le
  · have subgroupZMod_3 : 0 ≤ primrecSucc (fd x d) := by
      by_cases hE : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', heImpl⟩ := hE
        by_contra hneg
        have h1 : logLeNatAbs (fd x d) < logLeNatAbs (fd e'.1 e'.2) := he ⟨x, d⟩ e' heImpl (not_le.mp hneg)
        have h2 : logLeNatAbs (fd e'.1 e'.2) ≤ logLeNatAbs (pairIdentity x₀) := by rw [(hd e'.1 e'.2).2]; exact hx₀ e'.1
        linarith
      · exact hn x d fun e' heImpl => hE ⟨e', heImpl⟩
    exact xLeY_18 (hd x d).1 (h0 x₀).1 h (by rw [(h0 x₀).2]; exact subgroupZMod_3)

theorem primrecSuccIdentity_183 {F : Type} [Field F] {w w' : Valuation F Γ} {g : F} {x x' : Γ}
    {len : ℝ} (hx : x = w g) (hx' : x' = w' g) (ho : primrecSucc (w' g) = -primrecSucc (w g))
    (hl : logLeNatAbs (w' g) = logLeNatAbs (w g) - len * primrecSucc (w g)) :
    (x' = 0 ↔ x = 0) ∧ primrecSucc x' = -primrecSucc x ∧ logLeNatAbs x' = logLeNatAbs x - len * primrecSucc x := by
  subst hx hx'
  exact ⟨by simp only [Valuation.zero_iff], ho, hl⟩

theorem lenPos (hM : SubmonoidEndCondition_2) {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => algebraMapIff D δ a ζ) (hz : ζ ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (e e' : Σ x, (C.S x).Dir) (h : C.Edge e e') : ∃ len : ℝ, 0 < len ∧
    ((xi2 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        xi2 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      primrecSucc (xi2 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -primrecSucc (xi2 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      logLeNatAbs (xi2 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        logLeNatAbs (xi2 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * primrecSucc (xi2 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) ∧
    ((padicIntIffValuation D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      primrecSucc (padicIntIffValuation D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -primrecSucc (padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      logLeNatAbs (padicIntIffValuation D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        logLeNatAbs (padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * primrecSucc (padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) := by
  have : CharZero F := charZeroInProof_9 (K := K) (F := F)
  obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' h
  rw [← hδ]
  obtain ⟨hf, -⟩ := hM K F D ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) a ζ hz ha
    (fun g hg' => (hg g hg').2.2)
  obtain ⟨g1, hg1, h1, h1Impl⟩ := hf _ (Set.mem_insert _ _)
  obtain ⟨g2, hg2, h2, h2'⟩ := hf _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact ⟨len, hlen, primrecSuccIdentity_183 h1 h1Impl (hg g1 hg1).1 (hg g1 hg1).2.1,
    primrecSuccIdentity_183 h2 h2' (hg g2 hg2).1 (hg g2 hg2).2.1⟩

theorem primrecSuccNonneg_33 (hF : ForAllDataValuationIdentityCondition) (hE : SubmonoidEndPlaceCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (a : Fin 4 → F) (z : K)
    {B : Set F} (C : Complex 2 K F D B fun δ => algebraMapIff D δ a (algebraMap K F z))
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (hm : PlaceMaxCondition K a) (hB : algebraMapIdentity D a ⊆ B) (x : C.V)
    (d : (C.S x).Dir) (hd : ∀ e', ¬ C.Edge ⟨x, d⟩ e') :
    0 ≤ primrecSucc (xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) ∧
      0 ≤ primrecSucc (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact absurd h fun ⟨e', heImpl⟩ => hd e' heImpl
  · obtain ⟨h1, h2, -⟩ := hF K F D (C.S x) a z 1 hz ha d B hB h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hE K F D (C.S x) a z 1 hz ha hm d n hn h
    exact ⟨h1, h2⟩

theorem singleProdEqSingleMem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ algebraMapIff D δ a ζ := by
  have hlen : 0 < (rangeEqTop D δ a ζ).length := by simp [rangeEqTop]
  refine ⟨Pi.single ⟨0, hlen⟩ 1, fun i => ?_, ?_⟩
  · by_cases h : i = ⟨0, hlen⟩
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single ⟨0, hlen⟩]
    · rw [Pi.single_eq_same, zpow_one]; simp [rangeEqTop]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem rootIdentity_10 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => algebraMapIff D δ a ζ) (x : C.V) :
    (C.S x).finsuppStrictBound 2 = (C.S C.root).finsuppStrictBound 2 := by
  have := charZeroInProof_9 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hc := C.conn x
  induction hc with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨d, d', he⟩ := hbc
    rw [← ih, ← w2Impl (C.S c) d', ← w2Impl (C.S b) d]
    obtain ⟨-, len, -, H⟩ := C.edge ⟨b, d⟩ ⟨c, d'⟩ he
    obtain ⟨-, hl, -⟩ := H 2 (singleProdEqSingleMem D _ a ζ)
    have ho : ∀ (y : C.V) (d : (C.S y).Dir), primrecSucc ((C.S y).w d 2) = 0 := fun y d => by
      rw [e2, (C.S y).const]
    apply aEqB_16 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · simp only at hl
      rw [hl, ho b d]; simp
    · rw [ho c d', ho b d]

theorem xNePrimrecSucc_2 {γ : Γ} (h0 : γ ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0) :
    ∃ X : Γ, X ≠ 0 ∧ primrecSucc X = 0 ∧ X ^ 2 = γ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at subgroupZMod_3
    omega
  refine ⟨((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd g)).1 / 2, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, ?_, ?_⟩
  · simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_ofAdd,
      ofLex_toLex, neg_zero]
  · rw [sq, ← WithZero.coe_mul, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    apply ofLex_inj.mp
    rw [toAdd_mul, ofLex_add, toAdd_ofAdd, ofLex_toLex]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add, h2, add_zero]

theorem relationReflTransGen_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop) (x₁ : C.V)
    (h1 : P x₁) (hstepImpl : ∀ x d y d', P x → C.Edge ⟨x, d⟩ ⟨y, d'⟩ → P y) : ∀ x, P x := by
  have hiff : ∀ y z,
      Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      (P y ↔ P z) := by
    intro y z h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact ih.trans ⟨fun hb => hstepImpl _ d _ d' hb he,
        fun hc => hstepImpl _ d' _ d hc (C.symm _ _ he)⟩
  have oneLeExpExp : P C.root := (hiff _ _ (C.conn x₁)).mpr h1
  intro x
  exact (hiff _ _ (C.conn x)).mp oneLeExpExp


theorem sumNeClosedBall : ChoicePermConditionCondition := by
  intro symplecticGroupInProof_19 hmiss_3 hmiss_4 htargetInProof_2 schemeInProof_22 primesCondition_5 K F _ _ _ _ _ D a z B C hz ha hmiss hB polynomialPadicAlgCl_2
  have hCF : CharZero F := charZeroInProof_9 (K := K) (F := F)
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨x₀, hx₀⟩ := pairIdentityBound_9 C
    (fun x => xi2 D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z))
    (fun x d => xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z))
    (fun x => ⟨(symplecticGroupInProof_19 K F D (C.S x) a z 1 hz ha).1,
      (primrecSuccIdentity_115 D (C.S x).finsuppStrictBound (C.S x).δ0 a _ (C.S x).hPrimrecSuccEqZero).1⟩)
    (fun x d => ⟨((symplecticGroupInProof_19 K F D (C.S x) a z 1 hz ha).2 d).1,
      ((symplecticGroupInProof_19 K F D (C.S x) a z 1 hz ha).2 d).2.1⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, ⟨-, -, hl⟩, -⟩ := lenPos primesCondition_5 a _ C hz' ha e e' h
      have hFderivEqBy : ((primrecSucc (xi2 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
          < 0 := by exact_mod_cast hneg
      rw [hl]
      have := mul_neg_of_pos_of_neg hlen hFderivEqBy
      linarith)
    (fun x d h => (primrecSuccNonneg_33 htargetInProof_2 schemeInProof_22 a z C hz ha hmiss hB x d h).1)
  obtain ⟨X, hClosedBallMembership, hNeZeroIffExists_17, hX2⟩ := xNePrimrecSucc_2 (symplecticGroupInProof_19 K F D (C.S x₀) a z 1 hz ha).1
    (primrecSuccIdentity_115 D (C.S x₀).finsuppStrictBound (C.S x₀).δ0 a _ (C.S x₀).hPrimrecSuccEqZero).1
  have hBd : ∀ x, NumberFieldFinrankCondition_5 (C.S x) a (algebraMap K F z) X := fun x =>
    ⟨hClosedBallMembership, hNeZeroIffExists_17, by rw [hX2]; exact (hx₀ x).1, fun d => by rw [hX2]; exact (hx₀ x).2 d⟩
  obtain ⟨inlInProof, hxm⟩ := existsNotExistsExistsMemEqSup a (algebraMap K F z) C polynomialPadicAlgCl_2 ha hB
  obtain ⟨T, hTdef⟩ : ∃ T, T = (C.S C.root).finsuppStrictBound 2 * X := ⟨_, rfl⟩
  have hRootNeValuation : (C.S C.root).finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hT0Impl : T ≠ 0 := by rw [hTdef]; exact mul_ne_zero hRootNeValuation hClosedBallMembership
  have hPrimrecSuccIdentity_9 : primrecSucc T = 0 := by rw [hTdef]; exact primrecSuccEqZero_32 ((C.S C.root).hPrimrecSuccEqZero 2) hNeZeroIffExists_17
  have hEvalGtInl : ∀ x, (C.S x).finsuppStrictBound 2 * X = T := fun x => by rw [hTdef, rootIdentity_10 a _ C x]
  have argumentInProof : ∀ x d, (C.S x).w d 2 * X = T := fun x d => by rw [w2Impl (C.S x) d, hEvalGtInl]
  have hPrimrecSuccIdentity_56 : ∀ x, primrecSucc (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) = 0 := fun x =>
    (primrecSuccIdentity_115 D (C.S x).finsuppStrictBound (C.S x).δ0 a _ (C.S x).hPrimrecSuccEqZero).2
  have hN : ∀ x d, logLeNatAbs (max (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T) =
      logLeNatAbs (max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T) := fun x d => by
    have := hmiss_3 K F D (C.S x) a z X hz ha (hBd x) d
    rw [hEvalGtInl x] at this
    exact this
  have hMaxEqDivNonneg : ∀ x, max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T ≠ 0 := fun x =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hT0Impl) (le_max_right _ _))
  have hMaxDistinct : ∀ x d, max (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T ≠ 0 :=
    fun x d => ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hT0Impl) (le_max_right _ _))
  obtain ⟨x₁, hx₁⟩ := pairIdentityBound_9 C
    (fun x => max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T)
    (fun x d => max (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T)
    (fun x => ⟨hMaxEqDivNonneg x, primrecSuccEqZero_127 (hPrimrecSuccIdentity_56 x) hPrimrecSuccIdentity_9⟩)
    (fun x d => ⟨hMaxDistinct x d, hN x d⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, -, hz0Impl, -, hl⟩ := lenPos primesCondition_5 a _ C hz' ha e e' h
      rcases max_choice (padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) T
        with hm | hm
      · rw [hm] at hneg ⊢
        have hNeInProof : padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z) ≠ 0 := by
          intro h0; rw [h0] at hneg; simp [primrecSucc] at hneg
        have hne' : padicIntIffValuation D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a (algebraMap K F z) ≠ 0 :=
          fun h0 => hNeInProof (hz0Impl.mp h0)
        have hFderivEqBy : ((primrecSucc (padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
            < 0 := by exact_mod_cast hneg
        have := mul_neg_of_pos_of_neg hlen hFderivEqBy
        refine lt_of_lt_of_le ?_ (powLePowLeftSuccLeSuccLe hne' (le_max_left _ T))
        rw [hl]
        linarith
      · rw [hm, hPrimrecSuccIdentity_9] at hneg
        exact absurd hneg (lt_irrefl 0))
    (fun x d h => by
      rcases max_choice (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T with hm | hm
      · rw [hm]; exact (primrecSuccNonneg_33 htargetInProof_2 schemeInProof_22 a z C hz ha hmiss hB x d h).2
      · rw [hm, hPrimrecSuccIdentity_9])
  have hTop : ∀ x, padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) ≤ T ∧
      ∀ d, padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) ≤ T := by
    by_cases hle : padicIntIffValuation D (C.S x₁).finsuppStrictBound (C.S x₁).δ0 a (algebraMap K F z) ≤ T
    · have hg : max (padicIntIffValuation D (C.S x₁).finsuppStrictBound (C.S x₁).δ0 a (algebraMap K F z)) T = T :=
        max_eq_right hle
      intro x
      refine ⟨le_trans (le_max_left _ T) (le_of_le_of_eq (hx₁ x).1 hg),
        fun d => le_trans (le_max_left _ T) (le_of_le_of_eq ((hx₁ x).2 d) hg)⟩
    · exfalso
      replace hle := not_le.mp hle
      have carrierInProof_25 : ∀ x, T < padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) →
          max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T =
            max (padicIntIffValuation D (C.S x₁).finsuppStrictBound (C.S x₁).δ0 a (algebraMap K F z)) T →
          ¬ MatrixAlgCondition (C.S x) a ∧ ∀ d, padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) =
            padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) := by
        intro x hlt heq
        have hg : max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T =
            padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) := max_eq_left hlt.le
        refine hmiss_4 K F D (C.S x) a z X hz ha (hBd x) (by rw [hEvalGtInl x]; exact hlt) (fun d => ?_)
        calc padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
            ≤ max (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T := le_max_left _ _
          _ ≤ max (padicIntIffValuation D (C.S x₁).finsuppStrictBound (C.S x₁).δ0 a (algebraMap K F z)) T := (hx₁ x).2 d
          _ = padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) := by rw [← heq, hg]
      have hallImpl := relationReflTransGen_4 C
        (fun x => T < padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) ∧
          max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T =
            max (padicIntIffValuation D (C.S x₁).finsuppStrictBound (C.S x₁).δ0 a (algebraMap K F z)) T)
        x₁ ⟨hle, rfl⟩ (fun x d y d' hP h => by
          obtain ⟨-, hallImpl⟩ := carrierInProof_25 x hP.1 hP.2
          obtain ⟨len, hlen, -, hz0Impl, subgroupZMod_3, hl⟩ :=
            lenPos primesCondition_5 a _ C hz' ha ⟨x, d⟩ ⟨y, d'⟩ h
          dsimp only at hz0Impl subgroupZMod_3 hl
          have hed := hallImpl d
          have hAlgebraMapDistinct_31 : padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) ≠ 0 :=
            ne_of_gt (lt_of_le_of_lt zero_le hP.1)
          have hPrimrecSuccEqZero_8 : primrecSucc (padicIntIffValuation D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) = 0 := by
            rw [subgroupZMod_3, hed, hPrimrecSuccIdentity_56 x, neg_zero]
          have hl' : logLeNatAbs (padicIntIffValuation D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) =
              logLeNatAbs (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) := by
            rw [hl, hed, hPrimrecSuccIdentity_56 x]; simp
          have hne' : padicIntIffValuation D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) ≠ 0 := by
            intro h0; exact hAlgebraMapDistinct_31 (hed ▸ hz0Impl.mp h0)
          have hlt' : T < padicIntIffValuation D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) :=
            xLtY hne' (by
              rw [hl']; exact withZeroNeZeroIffExistsLt hT0Impl hAlgebraMapDistinct_31 (by rw [hPrimrecSuccIdentity_9, hPrimrecSuccIdentity_56 x]) hP.1) hT0Impl
          have hMaxIdentity_61 : logLeNatAbs (max (padicIntIffValuation D (C.S y).finsuppStrictBound (C.S y).δ0 a (algebraMap K F z)) T) =
              logLeNatAbs (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) := by
            rw [← hN y d', max_eq_left hlt'.le, hl']
          have hMaxIdentity_62 : max (padicIntIffValuation D (C.S y).finsuppStrictBound (C.S y).δ0 a (algebraMap K F z)) T =
              max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T :=
            aEqB_16 (hMaxEqDivNonneg y) (hMaxEqDivNonneg x) (by rw [hMaxIdentity_61, max_eq_left hP.1.le])
              (by rw [primrecSuccEqZero_127 (hPrimrecSuccIdentity_56 y) hPrimrecSuccIdentity_9, primrecSuccEqZero_127 (hPrimrecSuccIdentity_56 x) hPrimrecSuccIdentity_9])
          refine ⟨?_, hMaxIdentity_62.trans hP.2⟩
          by_contra hn
          replace hn := not_lt.mp hn
          rw [max_eq_right hn, max_eq_left hP.1.le] at hMaxIdentity_62
          exact absurd hMaxIdentity_62 (ne_of_lt hP.1))
      exact (carrierInProof_25 inlInProof (hallImpl inlInProof).1 (hallImpl inlInProof).2).1 hxm
  refine ⟨⟨inlInProof, hxm⟩, X, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · exact ⟨hBd x₀, hX2.symm, by rw [hEvalGtInl x₀]; exact (hTop x₀).1,
      fun d => by rw [argumentInProof x₀ d]; exact (hTop x₀).2 d⟩
  · exact ⟨hBd x, hx, by rw [hEvalGtInl x]; exact (hTop x).1, fun d => by rw [argumentInProof x d]; exact (hTop x).2 d⟩

end neZeroIffExists

theorem neZeroIffExists : ChoicePermConditionCondition := by
  exact neZeroIffExists.sumNeClosedBall

end Arithmetic.FourTermEighthPowers
