import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition

noncomputable section

namespace Arithmetic.FourTermFunctionFields

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv

namespace TwoAdicUniformBounds

theorem leAntisymmZeroLeLe_3 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  unfold logLeNatAbs
  rw [dif_neg hx, dif_neg hy]
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem xLeY_36 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : primrecSucc x = 0)
    (hy0 : primrecSucc y = 0) (h : logLeNatAbs x ≤ logLeNatAbs y) : x ≤ y := by
  unfold logLeNatAbs at h
  unfold primrecSucc at hx0 hy0
  rw [dif_neg hx, dif_neg hy] at h
  rw [dif_neg hx, neg_eq_zero] at hx0
  rw [dif_neg hy, neg_eq_zero] at hy0
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hx0, hy0]⟩

theorem iffValuationZeroIff_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) :
    S.w d g = 0 ↔ S.finsuppStrictBound g = 0 := by
  rw [Valuation.zero_iff, Valuation.zero_iff]

theorem valuationMapZeroLe {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g ≤ S.w d h) : S.finsuppStrictBound g ≤ S.finsuppStrictBound h := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := fun hh =>
    hgd (le_antisymm (by rw [hh, Valuation.map_zero] at hgh; exact hgh) zero_le)
  apply xLeY_36 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
    (S.hPrimrecSuccEqZero g) (S.hPrimrecSuccEqZero h)
  rw [← S.size d g, ← S.size d h]
  exact leAntisymmZeroLeLe_3 hgd hgh

theorem leAntisymmEq_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g = S.w d h) : S.finsuppStrictBound g = S.finsuppStrictBound h :=
  le_antisymm (valuationMapZeroLe S d hgh.le) (valuationMapZeroLe S d hgh.ge)

namespace placeMaxPrimrecSucc

theorem xEqY_87 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : primrecSucc x = 0)
    (hy0 : primrecSucc y = 0) (h : logLeNatAbs x = logLeNatAbs y) : x = y :=
  le_antisymm (xLeY_36 hx hy hx0 hy0 h.le)
    (xLeY_36 hy hx hy0 hx0 h.ge)

theorem dirEqArithmetic : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir), Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u = Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u ∧
      Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u ≠ 0 := by
  intro G intermediateFieldInProof_8 K F _ _ _ _ _ D u aevalElim_16 isIntegralInProof_181 B hB C y d
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have hmapImpl : algebraMap K F 2 = 2 := map_ofNat _ 2
  have h2 : (2 : F) ≠ 0 := by
    rw [← hmapImpl]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 h2K
  have hsmImpl : (C.S y).finsuppStrictBound 2 < 1 := by
    have := (C.S y).small
    simpa using this
  have hw2Impl : (C.S y).w d 2 = (C.S y).finsuppStrictBound 2 := by
    refine xEqY_87 ((Valuation.ne_zero_iff _).2 h2) ((Valuation.ne_zero_iff _).2 h2)
      ?_ ((C.S y).hPrimrecSuccEqZero 2) ((C.S y).size d 2)
    have := (C.S y).const d 2
    rwa [hmapImpl] at this
  have hSymbol_24 : (C.S y).w d 2 < 1 := hw2Impl ▸ hsmImpl
  obtain ⟨t, hBt, -⟩ := C.levelSeven y
  obtain ⟨q0, hq0Impl⟩ := G.1.1.1 K F D u aevalElim_16 (C.S y).finsuppStrictBound (C.S y).δ0 t hsmImpl (C.S y).subgroupEquivIdentity hBt.1
  have hR0Impl := (G.1.2.1 K F D u aevalElim_16 (C.S y).finsuppStrictBound (C.S y).δ0 q0 hsmImpl (C.S y).subgroupEquivIdentity hq0Impl).1
  have hInsertNotMem := (G.1.2.1 K F D u aevalElim_16 ((C.S y).w d) ((C.S y).δ d) (C.q y d) hSymbol_24 ((C.S y).ap d)
    (C.frob y d)).1
  have hlg := G.1.2.2.1 K F D u aevalElim_16 (C.S y) q0 (C.q y) ⟨t, hBt⟩ hq0Impl (C.frob y) d
  have hodd : primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
    (intermediateFieldInProof_8 K F D u aevalElim_16 isIntegralInProof_181 B hB C).1.2 y |>.1 d
  have fromBlocksEqCardIdentity : primrecSucc (Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u) = 0 := by
    obtain ⟨g, -, hg, -⟩ :=
      (G.2.2.2.2.2.2.2.2.2 K F D u aevalElim_16 (C.S y).finsuppStrictBound (C.S y).finsuppStrictBound (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
    rw [hg]; exact (C.S y).hPrimrecSuccEqZero g
  exact ⟨xEqY_87 hInsertNotMem hR0Impl hodd fromBlocksEqCardIdentity hlg, hR0Impl⟩

theorem arithmeticLevelSeven_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem mulEqPrimrecSucc_10 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b ∧ primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold logLeNatAbs primrecSucc
  simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  constructor
  · rfl
  · rw [← neg_add]; rfl

theorem dirInProof_3 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {t : F} (ht : MaxCondition_4 S.finsuppStrictBound t) : Nonempty S.Dir := by
  by_contra hNeInProof
  rw [not_nonempty_iff] at hNeInProof
  obtain ⟨c, hc⟩ := S.scale t
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hc
    exact ht.1 hc
  obtain ⟨c', hc'⟩ := S.regular (t / algebraMap K F c) (fun d => hNeInProof.elim d)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(c * c')) two_pos
  have h1 := ht.2.1 (algebraMap K F a) 1
  have h2 : algebraMap K F a ^ 2 + t * 1 ^ 2 =
      algebraMap K F c * (t / algebraMap K F c - algebraMap K F c') := by
    rw [← map_pow, ha, map_neg, map_mul]
    field_simp
    ring
  rw [h2, Valuation.map_mul, Valuation.map_one, one_pow, mul_one] at h1
  have algebraMapInProof_149 : S.finsuppStrictBound (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h3 : S.finsuppStrictBound (algebraMap K F c) * S.finsuppStrictBound (t / algebraMap K F c - algebraMap K F c') <
      S.finsuppStrictBound (algebraMap K F c) := mul_lt_of_lt_one_right (zero_lt_iff.2 algebraMapInProof_149) hc'
  rw [h1, ← hc] at h3
  exact lt_irrefl _ (lt_of_le_of_lt (le_max_right _ _) h3)

theorem addLeMax_59 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (a b : F) : isUnitIffEval w v (a + b) ≤ max (isUnitIffEval w v a) (isUnitIffEval w v b) := by
  have key : ∀ x y : F, w x ≤ w y → isUnitIffEval w v x ≤ isUnitIffEval w v y := by
    intro x y h
    unfold isUnitIffEval
    have hr : ∀ e : F, (∏ i, v i) ^ 2 * e ^ 7 / v 0 = (∏ i, v i) ^ 2 / v 0 * e ^ 7 :=
      fun e => by ring
    rw [hr, hr, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) _) 7
  rcases le_total (w a) (w b) with h | h
  · exact (key _ _ ((w.map_add a b).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add a b).trans (max_le le_rfl h))).trans (le_max_left _ _)

theorem mulBoundInProof_360 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {R : Γ} (hR : primrecSucc R = 0) (hR0Impl : R ≠ 0)
    {g h : F} (hgh : S.w d g ≤ S.w d h * R) : S.finsuppStrictBound g ≤ S.finsuppStrictBound h * R := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero, zero_mul] at hgh
    exact hgd (le_antisymm hgh zero_le)
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hNatDegreeEqPolynomial : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  obtain ⟨l1, -⟩ := mulEqPrimrecSucc_10 hNatDegreeEqPolynomial hR0Impl
  obtain ⟨analyticAtInProof, starIdentitySubEqAddNeg⟩ := mulEqPrimrecSucc_10 listHeightLog hR0Impl
  apply xLeY_36 ((Valuation.ne_zero_iff _).2 hg) (mul_ne_zero listHeightLog hR0Impl) (S.hPrimrecSuccEqZero g)
    (by rw [starIdentitySubEqAddNeg, S.hPrimrecSuccEqZero h, hR, add_zero])
  rw [analyticAtInProof, ← S.size d g, ← S.size d h, ← l1]
  exact leAntisymmZeroLeLe_3 hgd hgh

theorem permLeArithmetic : placeMax → PrimCondition → SubmonoidEndCondition fun {_ F} _ _ _ {D} u {_} C =>
    ∀ y, (∃ q0 : F → F, BoundMaxOfFnData (C.S y).finsuppStrictBound (C.S y).δ0 q0) ∧ ∀ q0 : F → F, BoundMaxOfFnData (C.S y).finsuppStrictBound (C.S y).δ0 q0 →
      SubmoduleCondition D (C.S y).finsuppStrictBound (C.S y).δ0 q0 u ∧ ∀ (σ : Perm (Fin 4)) E, GamEquivCondition D (C.S y).finsuppStrictBound (C.S y).δ0 q0 (u ∘ σ) E →
        isUnitIffEval (C.S y).finsuppStrictBound (u ∘ σ) E ≤ (C.S y).finsuppStrictBound 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y
  obtain ⟨t, ht, -, -⟩ := C.levelSeven y
  have finsuppSingle_53 : (C.S y).finsuppStrictBound 2 < 1 := by simpa using (C.S y).small
  refine ⟨hG.1.1.1 K F D u arithmeticLevelSeven_35 (C.S y).finsuppStrictBound (C.S y).δ0 t finsuppSingle_53 (C.S y).subgroupEquivIdentity ht.1, ?_⟩
  intro q0 hq0Impl
  have hSymbol_41 : ∃ t, FieldCharZeroCharZeroQuotData (C.S y) t := ⟨t, ht⟩
  obtain ⟨d⟩ := dirInProof_3 (C.S y) ht.1
  obtain ⟨hInsertNotMem, hR0Impl⟩ := dirEqArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y d
  obtain ⟨submoduleMatrix_214, hNatDegreeLeN_2⟩ := hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C
  have hflatImpl : primrecSucc (Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u) = 0 := by
    have h := (submoduleMatrix_214.2 y).1 d
    unfold Arithmetic.LevelSeven.valuationIdentity_5 at h
    rwa [hInsertNotMem] at h
  have hRootNeValuation : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hPrimrecSuccIdentity_4 : primrecSucc (1 : Γ) = 0 := by
    unfold primrecSucc
    rw [dif_neg one_ne_zero]
    rfl
  have h2InProof_3 : (C.S y).w d 2 < 1 := by
    have subgroupZMod_3 : primrecSucc ((C.S y).w d 2) = 0 := by
      have h := (C.S y).const d 2
      rwa [map_ofNat] at h
    rw [← not_le]
    intro h1
    have h := leAntisymmZeroLeLe_3 one_ne_zero h1
    rw [(C.S y).size d 2] at h
    exact absurd (xLeY_36 one_ne_zero ((Valuation.ne_zero_iff _).2 hRootNeValuation) hPrimrecSuccIdentity_4
      ((C.S y).hPrimrecSuccEqZero 2) h) (not_le.2 finsuppSingle_53)
  have hsymm := hG.1.2.1 K F D u arithmeticLevelSeven_35 (C.S y).finsuppStrictBound (C.S y).δ0 q0 finsuppSingle_53 (C.S y).subgroupEquivIdentity hq0Impl
  have hbound : ∀ (σ : Perm (Fin 4)) E, GamEquivCondition D (C.S y).finsuppStrictBound (C.S y).δ0 q0 (u ∘ σ) E →
      isUnitIffEval (C.S y).finsuppStrictBound (u ∘ σ) E ≤ (C.S y).finsuppStrictBound 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u := by
    intro σ E hE
    obtain ⟨σ', E', hσ', hEImpl⟩ := (hG.1.2.2.2.1 K F D u arithmeticLevelSeven_35 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      h2InProof_3 ((C.S y).ap d) (C.frob y d)).1 (σ 0)
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ', E'), hσ', hEImpl⟩
    have hValuationLeOne : normedFieldEqNorm D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        isUnitIffEval ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold normedFieldEqNorm
      exact dif_pos hex
    have hc := hex.choose_spec
    generalize hex.choose = c at hValuationLeOne hc
    obtain ⟨hc0, hc2Impl⟩ := hc
    have hτ : (σ⁻¹ * c.1) 0 = 0 := by simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
      funext i
      simp
    have hA := hG.1.2.2.2.2.1 K F D (u ∘ σ) (arithmeticLevelSeven_15 arithmeticLevelSeven_35 σ) (C.S y) q0 (C.q y)
      hSymbol_41 hq0Impl (C.frob y) d (σ⁻¹ * c.1) E c.2 hτ hE (by rw [hcomp]; exact hc2Impl)
    rw [hsymm.2.1 σ] at hA
    have hnuImpl : isUnitIffEval (C.S y).finsuppStrictBound (u ∘ σ) c.2 = isUnitIffEval (C.S y).finsuppStrictBound (u ∘ c.1) c.2 := by
      unfold isUnitIffEval
      have hp : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = ∏ i, u i := fun τ => Equiv.prod_comp τ u
      rw [hp σ, hp c.1]
      simp only [Function.comp_apply, hc0]
    have he : isUnitIffEval (C.S y).finsuppStrictBound (u ∘ c.1) c.2 ≤
        (C.S y).finsuppStrictBound 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u := by
      have hq := hNatDegreeLeN_2 y d (σ 0)
      rw [hValuationLeOne, hInsertNotMem] at hq
      unfold isUnitIffEval at hq ⊢
      rw [← Valuation.map_pow, ← Valuation.map_pow] at hq ⊢
      exact mulBoundInProof_360 (C.S y) d hflatImpl hR0Impl hq
    have hsum := addLeMax_59 (C.S y).finsuppStrictBound (u ∘ σ) (E - c.2) c.2
    rw [sub_add_cancel, hnuImpl] at hsum
    exact hsum.trans (max_le hA he)
  refine ⟨?_, hbound⟩
  intro σ E hE
  have hw2Impl : (C.S y).finsuppStrictBound 2 ^ 49 < 1 := pow_lt_one₀ zero_le finsuppSingle_53 (by norm_num)
  exact lt_of_le_of_lt (hbound σ E hE) (mul_lt_of_lt_one_left (zero_lt_iff.2 hR0Impl) hw2Impl)

theorem oneStrictBound_85 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h0 : S.finsuppStrictBound 2 < 1 := by have := S.small; simpa using this
  by_cases h2 : (2 : F) = 0
  · rw [h2, Valuation.map_zero]; exact zero_lt_one
  have hd : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hw0 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have subgroupZMod_3 : primrecSucc (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
  exact lt_of_le_of_lt (xLeY_36 hd hw0 subgroupZMod_3 (S.hPrimrecSuccEqZero 2) (by rw [S.size d 2])) h0

theorem maxBound_164 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) : isUnitIffEval w v E ≤ max (isUnitIffEval w v (E - E')) (isUnitIffEval w v E') := by
  have h : w E ≤ max (w (E - E')) (w E') := by
    have := w.map_add (E - E') E'; rwa [sub_add_cancel] at this
  unfold isUnitIffEval
  simp only [map_div₀, map_mul, map_pow]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (by gcongr; exact zero_le)
  · exact le_max_of_le_right (by gcongr; exact zero_le)

theorem arithmeticLevelSeven_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne := fun i => h.ne (σ i)
  off := fun i j hij => h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem permGt_2 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y d, SubmoduleCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u ∧ ∀ (σ : Perm (Fin 4)) E,
      GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E →
        isUnitIffEval ((C.S y).w d) (u ∘ σ) E ≤ (C.S y).w d 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y d
  have hBA := dirEqArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y d
  have hQ' := hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C
  obtain ⟨⟨hAlg, liftCondition_216, symplecticGroupInProof_19, hNeZeroIffExists_12, hSymbol_60, hSymbol_14⟩, -⟩ := hG
  have h2 := oneStrictBound_85 (C.S y) d
  have hLamMembership := (C.S y).ap d
  have hLinearIndependentGt := C.frob y d
  have key : ∀ (σ : Perm (Fin 4)) E,
      GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E → isUnitIffEval ((C.S y).w d) (u ∘ σ) E ≤
        max ((C.S y).w d 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u)
        (normedFieldEqNorm D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0)) := by
    intro σ E hE
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
    have hValuationLeOne : normedFieldEqNorm D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        isUnitIffEval ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold normedFieldEqNorm; rw [dif_pos hex]
    have hc := hex.choose_spec
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * hex.choose.1) = u ∘ hex.choose.1 := by
      ext i; simp
    have hN := ((hNeZeroIffExists_12 K F D (u ∘ σ) (arithmeticLevelSeven_17 arithmeticLevelSeven_35 σ) _ _ _ h2 hLamMembership hLinearIndependentGt).2 E hE).2
      (σ⁻¹ * hex.choose.1) hex.choose.2 (by simp [Perm.mul_apply, hc.1])
      (by rw [hcomp]; exact hc.2)
    rw [(liftCondition_216 K F D u arithmeticLevelSeven_35 _ _ _ h2 hLamMembership hLinearIndependentGt).2.1 σ] at hN
    have hValuationIff : isUnitIffEval ((C.S y).w d) (u ∘ σ) hex.choose.2 =
        isUnitIffEval ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold isUnitIffEval
      simp only [Function.comp_apply, hc.1, Equiv.prod_comp]
    rw [hValuationLeOne, ← hValuationIff]
    exact le_trans (maxBound_164 _ _ E hex.choose.2) (max_le_max hN le_rfl)
  refine ⟨fun σ E hE => lt_of_le_of_lt (key σ E hE) (max_lt ?_ ?_), fun σ E hE =>
    le_trans (key σ E hE) (max_le le_rfl (hQ'.2 y d (σ 0)))⟩
  · have hR : Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u ≠ 0 := by rw [hBA.1]; exact hBA.2
    have hp : (C.S y).w d 2 ^ 49 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hR) hp
  · obtain ⟨Y, -, hHahnSeriesIdentity, hOneIdentity_12⟩ := (hQ'.1.2 y).2 (σ 0) d |>.2 (by simp)
    rw [hBA.1]; exact lt_of_le_of_lt hHahnSeriesIdentity hOneIdentity_12

theorem subringIdentityIdentity_130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem subringIdentityIdentity_154 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  have h1 : subringIdentity D (g / h * h) = subringIdentity D (g / h) + subringIdentity D h :=
    subringIdentityIdentity_130 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem subringIdentityIdentity_143 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    subringIdentity D (a / c) = subringIdentity D (a / b) + subringIdentity D (b / c) := by
  rw [subringIdentityIdentity_154 D ha hc, subringIdentityIdentity_154 D ha hb,
    subringIdentityIdentity_154 D hb hc]; ring

theorem arithmeticLevelSeven_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem unfoldLeAntisymmEq_51 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · exact Finset.sup_le fun i _ => by
      have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
      simpa using this

theorem unfoldEqInProof_42 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [unfoldLeAntisymmEq_51]; rfl

theorem unfoldSubringIdentityEq_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  have h : subringIdentity D (u j / u i) = -subringIdentity D (u i / u j) := by
    rw [subringIdentityIdentity_154 D (hu j) (hu i), subringIdentityIdentity_154 D (hu i) (hu j)]; ring
  rw [h, neg_pow, mul_comm (u j) (u i)]
  congr 1
  rw [show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg]

theorem arithmeticIdentity_60 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [unfoldEqInProof_42]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · exact Finset.sup_le fun c _ => by
      have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa using this

theorem submoduleCondition_61 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hR : ∀ σ : Perm (Fin 4), Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ σ) = Arithmetic.LevelSeven.dEqAdd D w δ u) (hL : SubmoduleCondition D w δ q u)
    (τ : Perm (Fin 4)) : SubmoduleCondition D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem swapIdentity_23 {F : Type} (u : Fin 4 → F) :
    existsFrameFlat u = u ∘ (swap 0 2 * swap 1 3 : Perm (Fin 4)) := by
  funext i; fin_cases i <;> rfl

theorem swapIdentity_10 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w u = u ∘ ((if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) *
      (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))) := rfl

theorem arithmeticIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (existsFrameFlat u) = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
  rw [swapIdentity_23]
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [unfoldEqInProof_42, unfoldEqInProof_42]
  simp [swap_apply_of_ne_of_ne, max_comm]

theorem arithmeticIdentity_39 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (sumIdentityUnfoldEq w u) = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
  rw [swapIdentity_10]
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [unfoldEqInProof_42, unfoldEqInProof_42]
  split_ifs <;> simp [swap_apply_of_ne_of_ne, unfoldSubringIdentityEq_6 D w hu 1 0,
    unfoldSubringIdentityEq_6 D w hu 3 2]

theorem leSupMemUnivLe_18 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (i : Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem valueEqZero_979 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp subringIdentity
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem maxBound_101 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4)
    (hi : w (u i) ≤ w (u 3)) (h23 : w (u 2) = w (u 3)) :
    pp D w u i 2 ≤ max (pp D w u i 3) (pp D w u 2 3) := by
  have hm : subringIdentity D (u 2 / u 3) = -subringIdentity D (u 3 / u 2) := by
    rw [subringIdentityIdentity_154 D (hu 2) (hu 3), subringIdentityIdentity_154 D (hu 3) (hu 2)]; ring
  unfold pp
  rw [subringIdentityIdentity_143 D (hu i) (hu 3) (hu 2), hm]
  simp only [div_eq_mul_inv, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, h23]
  rcases le_total (w (subringIdentity D (u 3 / u 2))) (w (subringIdentity D (u i * (u 3)⁻¹))) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have : w (subringIdentity D (u i * (u 3)⁻¹) + subringIdentity D (u 3 * (u 2)⁻¹)) ≤ w (subringIdentity D (u i * (u 3)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl (by simpa [div_eq_mul_inv] using h))
    gcongr
  · refine le_trans ?_ (le_max_right _ _)
    have : w (subringIdentity D (u i * (u 3)⁻¹) + subringIdentity D (u 3 * (u 2)⁻¹)) ≤ w (subringIdentity D (u 3 * (u 2)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le (by simpa [div_eq_mul_inv] using h) le_rfl)
    gcongr

theorem maxLeOne {s Θ t : Γ} (ht : t < 1) (hTBound_3 : Θ ≤ t) (hSBound_11 : Θ ≤ s)
    (hs : s ≠ 0) : max (t ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7) ≤ 1 := by
  have hOneStrictBound_2 : Θ ≤ 1 := hTBound_3.trans ht.le
  refine max_le ?_ (pow_le_one₀ zero_le hOneStrictBound_2)
  have hEquivIdentity : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  rw [div_le_iff₀ (zero_lt_iff.2 hEquivIdentity), one_mul]
  calc t ^ 7 * Θ ^ 4 ≤ 1 * Θ ^ 3 := by
        rw [pow_succ Θ 3, mul_comm (Θ ^ 3) Θ, ← mul_assoc]
        gcongr
        exact mul_le_one' (pow_le_one₀ zero_le ht.le) hOneStrictBound_2
    _ ≤ s ^ 3 := by rw [one_mul]; exact pow_le_pow_left₀ zero_le hSBound_11 3

theorem lamValuationLe {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (h01Impl : w (b 0) ≤ w (b 1)) (hL : w (lam D b) ≠ 0)
    (c3Impl : w (b 0 / b 1 * tA D b ^ 7) ≤ 1) : pp D w b 0 3 ≤ pp D w b 1 3 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hz : subringIdentity D (b 0 / b 3) = lam D b * (tA D b + 1) := by
    rw [subringIdentityIdentity_143 D (hb 0) (hb 1) (hb 3)]
    have hl' : subringIdentity D (b 1 / b 3) ≠ 0 := hl
    unfold tA lam; rw [mul_add, mul_div_cancel₀ _ hl', mul_one]
  have key : w (b 0) * w (tA D b + 1) ^ 7 ≤ w (b 1) := by
    rcases le_or_gt (w (tA D b)) 1 with h | h
    · have : w (tA D b + 1) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le h (by rw [Valuation.map_one]))
      calc w (b 0) * w (tA D b + 1) ^ 7 ≤ w (b 0) * 1 := by
            gcongr; exact pow_le_one₀ zero_le this
        _ ≤ w (b 1) := by rw [mul_one]; exact h01Impl
    · have e : w (tA D b + 1) = w (tA D b) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact h)
      have e2 : w (b 0) * w (tA D b) ^ 7 = w (b 0 / b 1 * tA D b ^ 7) * w (b 1) := by
        rw [← Valuation.map_pow, ← Valuation.map_mul, ← Valuation.map_mul]
        congr 1; field_simp [hb 1]
      rw [e, e2]
      calc w (b 0 / b 1 * tA D b ^ 7) * w (b 1) ≤ 1 * w (b 1) := by gcongr
        _ = w (b 1) := one_mul _
  unfold pp
  have hl1Impl : lam D b = subringIdentity D (b 1 / b 3) := rfl
  rw [hz, ← hl1Impl, mul_pow]
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  calc w (b 0) * w (b 3) * (w (lam D b) ^ 7 * w (tA D b + 1) ^ 7)
      = (w (b 0) * w (tA D b + 1) ^ 7) * (w (b 3) * w (lam D b) ^ 7) := by ac_rfl
    _ ≤ w (b 1) * (w (b 3) * w (lam D b) ^ 7) := by gcongr
    _ = w (b 1) * w (b 3) * w (lam D b) ^ 7 := by ac_rfl

theorem leAntisymmNotLtEq {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hsum : ∑ i, b i = 0) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = maxCoordinateValuation w b)
    (hs : w (b 0 + b 1) < maxCoordinateValuation w b) : w (b 2) = w (b 3) := by
  refine le_antisymm h23 (not_lt.1 fun h => ?_)
  have e : b 2 + b 3 = -(b 0 + b 1) := by
    rw [Fin.sum_univ_four] at hsum; linear_combination hsum
  have := Valuation.map_add_eq_of_lt_right w h
  rw [e, Valuation.map_neg, h3] at this
  exact (ne_of_lt hs) this

theorem arithmeticIdentity_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (h01Impl : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = maxCoordinateValuation w b) (hs : w (b 0 + b 1) < maxCoordinateValuation w b) (hL : w (lam D b) ≠ 0)
    (c3Impl : w (b 0 / b 1 * tA D b ^ 7) ≤ 1) (hnn : Arithmetic.LevelSeven.pairedWronskianRatio D w b < Arithmetic.LevelSeven.maxWronskianRatio D w b) :
    Arithmetic.LevelSeven.maxWronskianRatio D w b = pp D w b 1 3 := by
  have epsInProof_12 := leAntisymmNotLtEq w hsum h23 h3 hs
  have addIdentity_62 := lamValuationLe D w hb h01Impl hL c3Impl
  have hAddNeZero_2 : w (b 0) ≤ w (b 3) := h01Impl.trans (h3 ▸ leSupMemUnivLe_18 w b 1)
  have h13 : w (b 1) ≤ w (b 3) := h3 ▸ leSupMemUnivLe_18 w b 1
  have hNonnegativeEqKey_2 := maxBound_101 D w hb 0 hAddNeZero_2 epsInProof_12
  have nonnegativeIdentity_3 := maxBound_101 D w hb 1 h13 epsInProof_12
  have subIsSymm := unfoldSubringIdentityEq_6 D w hb
  have hP0NeP1 : pp D w b 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w b := le_max_left _ _
  have hP2Distinct : pp D w b 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w b := le_max_right _ _
  set X := pp D w b 1 3
  have all : ∀ i j, pp D w b i j ≤ max X (Arithmetic.LevelSeven.pairedWronskianRatio D w b) := by
    intro i j
    have A := le_trans hP0NeP1 (le_max_right X (Arithmetic.LevelSeven.pairedWronskianRatio D w b))
    have B := le_trans hP2Distinct (le_max_right X (Arithmetic.LevelSeven.pairedWronskianRatio D w b))
    have C := le_trans addIdentity_62 (le_max_left X (Arithmetic.LevelSeven.pairedWronskianRatio D w b))
    have E := hNonnegativeEqKey_2.trans (max_le_max addIdentity_62 hP2Distinct)
    have G := nonnegativeIdentity_3.trans (max_le_max (le_refl X) hP2Distinct)
    have H := le_max_left X (Arithmetic.LevelSeven.pairedWronskianRatio D w b)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, valueEqZero_979 D w hb]
    · exact zero_le
    · exact A
    · exact E
    · exact C
    · rw [subIsSymm]; exact A
    · exact zero_le
    · exact G
    · exact H
    · rw [subIsSymm]; exact E
    · rw [subIsSymm]; exact G
    · exact zero_le
    · exact B
    · rw [subIsSymm]; exact C
    · rw [subIsSymm]; exact H
    · rw [subIsSymm]; exact B
    · exact zero_le
  have hle : Arithmetic.LevelSeven.maxWronskianRatio D w b ≤ max X (Arithmetic.LevelSeven.pairedWronskianRatio D w b) := Finset.sup_le fun c _ => all c.1 c.2
  have hgeImpl : X ≤ Arithmetic.LevelSeven.maxWronskianRatio D w b :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w b c.1 c.2) (Finset.mem_univ (1, 3))
  refine le_antisymm ?_ hgeImpl
  rcases le_total X (Arithmetic.LevelSeven.pairedWronskianRatio D w b) with h | h
  · rw [max_eq_right h] at hle; exact absurd (lt_of_lt_of_le hnn hle) (lt_irrefl _)
  · rwa [max_eq_left h] at hle

theorem unfoldMaxEqRightEq_2 {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (h01Impl : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = maxCoordinateValuation w b) :
    smallerPairValuationRatio w b = w (b 1 / b 3) := by
  unfold smallerPairValuationRatio
  rw [max_eq_right h01Impl, max_eq_right h23,
    min_eq_left (h3 ▸ leSupMemUnivLe_18 w b 1), ← h3, Valuation.map_div]

theorem lamIdentity_127 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (h3 : w (b 3) = maxCoordinateValuation w b) : pp D w b 1 3 = w (b 1 / b 3 * lam D b ^ 7) := by
  unfold pp lam
  rw [← h3, ← Valuation.map_pow, ← Valuation.map_div]
  congr 1
  field_simp [hb 3]

theorem arithmeticEqLam_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (h01Impl : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = maxCoordinateValuation w b) (hs : w (b 0 + b 1) < maxCoordinateValuation w b) (hL : w (lam D b) ≠ 0)
    (c3Impl : w (b 0 / b 1 * tA D b ^ 7) ≤ 1) (hnn : Arithmetic.LevelSeven.pairedWronskianRatio D w b < Arithmetic.LevelSeven.maxWronskianRatio D w b)
    (coefficientNormInProof : ¬ CondSuccCondition D w b → Arithmetic.LevelSeven.dEqAdd D w δ b = (smallerPairValuationRatio w b * Arithmetic.LevelSeven.maxWronskianRatio D w b) ^ 14)
    (hT2Impl : CondSuccCondition D w b → Arithmetic.LevelSeven.dEqAdd D w δ b = (smallerPairValuationRatio w b * Arithmetic.LevelSeven.maxWronskianRatio D w b) ^ 6 * Arithmetic.LevelSeven.maxNonnegative D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      Arithmetic.LevelSeven.dEqAdd D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * nonnegativeMaxNonnegative D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else Arithmetic.LevelSeven.dEqAdd D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D w b = w (b 1 / b 3 * lam D b ^ 7) := by
    rw [arithmeticIdentity_25 D w hb hsum h01Impl h23 h3 hs hL c3Impl hnn,
      lamIdentity_127 D w hb h3]
  have hscImpl := unfoldMaxEqRightEq_2 w h01Impl h23 h3
  have argumentInProof_6 : CondSuccCondition D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [hT2Impl (argumentInProof_6.2 hc), hscImpl, hep]
    have hPermIdentity : w (b 0) = w (b 1) := by
      refine le_antisymm h01Impl (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have epsInProof_12 := leAntisymmNotLtEq w hsum h23 h3 hs
    have hjs : Arithmetic.LevelSeven.maxNonnegative D w δ b = w (b 1 * b 1 * b 3 * b 3 * nonnegativeMaxNonnegative D δ b ^ 7 * b 3 ^ 3) := by
      unfold Arithmetic.LevelSeven.maxNonnegative
      rw [if_pos (argumentInProof_6.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, hPermIdentity, epsInProof_12]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ CondSuccCondition D w b := fun h => hc (argumentInProof_6.1 h)
    rw [coefficientNormInProof hn, hscImpl, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring

theorem unfoldPermLe {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (sumIdentityUnfoldEq w u 0) ≤ w (sumIdentityUnfoldEq w u 1) ∧ w (sumIdentityUnfoldEq w u 2) ≤ w (sumIdentityUnfoldEq w u 3) := by
  unfold sumIdentityUnfoldEq
  split_ifs with h1 h2 h2 <;> simp only [Function.comp, Perm.coe_one, id,
      swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt ‹_› | exact not_lt.1 ‹_›

theorem addIdentity_989 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w u 0 + sumIdentityUnfoldEq w u 1 = u 0 + u 1 := by
  unfold sumIdentityUnfoldEq
  split_ifs <;> simp [swap_apply_of_ne_of_ne, add_comm]

theorem lamIdentity_108 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) :
    lam D (existsFrameFlat b) = -lam D b := by
  show subringIdentity D (b 3 / b 1) = -subringIdentity D (b 1 / b 3)
  rw [subringIdentityIdentity_154 D (hb 3) (hb 1), subringIdentityIdentity_154 D (hb 1) (hb 3)]; ring

theorem maxBound_208 : placeMax → submonoidEnd_2 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F) (Θ : Γ),
    w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → BoundMaxOfFnData w δ q → SubmoduleCondition D w δ q u → Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u →
    w (u 0 + u 1) < maxCoordinateValuation w u → w (lam D (sumIdentityUnfoldEq w u)) ≠ 0 → Θ ≠ 0 → Θ ≤ w 2 →
    (∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (b 3) = maxCoordinateValuation w b → Θ ≤ w (b 1 / b 3) ∧
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      w (b 0 / b 1 * tA D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7)) →
    ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (b 3) = maxCoordinateValuation w b →
      if w (b 0 + b 1) < w (b 1) then
        Arithmetic.LevelSeven.dEqAdd D w δ u * w (b 1 / b 3) ^ 28 = w (b 1 * nonnegativeMaxNonnegative D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
      else Arithmetic.LevelSeven.dEqAdd D w δ u = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  intro G K F _ _ _ _ _ D u hu w δ q Θ h2 hap isIntegralInProof_184 hlowImpl hnn hs hL0Impl _ hTBound_3 hclImpl b hbmImpl h3
  have hsy := (G.1.2.1 K F D u hu w δ q h2 hap isIntegralInProof_184).2.1
  have hNeInProof := hu.ne
  obtain ⟨c1, -, c3Impl⟩ := hclImpl b hbmImpl h3
  have hBelowIdentity : b = sumIdentityUnfoldEq w u ∨ b = existsFrameFlat (sumIdentityUnfoldEq w u) := by simpa using hbmImpl
  obtain ⟨σ, hTIdentity_2, h01Impl, h23, hsbImpl, hLbImpl, nonnegativeInProof_10⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (b 0 + b 1) < maxCoordinateValuation w u ∧ w (lam D b) ≠ 0 ∧
      Arithmetic.LevelSeven.pairedWronskianRatio D w b = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    have hslImpl := unfoldPermLe w u
    rcases hBelowIdentity with h | h <;> rw [h]
    · exact ⟨_, swapIdentity_10 w u, hslImpl.1, hslImpl.2, by rw [addIdentity_989]; exact hs,
        hL0Impl, arithmeticIdentity_39 D w hNeInProof⟩
    · have hsn : ∀ i, sumIdentityUnfoldEq w u i ≠ 0 := by
        rw [swapIdentity_10]; exact fun i => hNeInProof _
      have hss : Arithmetic.LevelSeven.SubMatrixRelEqCases D (sumIdentityUnfoldEq w u) := by
        rw [swapIdentity_10]; exact arithmeticLevelSeven_22 hu _
      have e : existsFrameFlat (sumIdentityUnfoldEq w u) 0 + existsFrameFlat (sumIdentityUnfoldEq w u) 1 = -(sumIdentityUnfoldEq w u 0 + sumIdentityUnfoldEq w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show sumIdentityUnfoldEq w u 2 + sumIdentityUnfoldEq w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), sumIdentityUnfoldEq w u = u ∘ π := ⟨_, swapIdentity_10 w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [swapIdentity_23, hπ]; rfl, hslImpl.2, hslImpl.1,
        ?_, ?_, ?_⟩
      · rw [e, Valuation.map_neg, addIdentity_989]; exact hs
      · rw [lamIdentity_108 D hsn, Valuation.map_neg]; exact hL0Impl
      · rw [arithmeticIdentity_9, arithmeticIdentity_39 D w hNeInProof]
  subst hTIdentity_2
  have hbs : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) := arithmeticLevelSeven_22 hu σ
  have hb := hbs.ne
  have hZModIdentity_17 : SubmoduleCondition D w δ q (u ∘ σ) := submoduleCondition_61 hsy hlowImpl σ
  have hnn' : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) := by
    rw [nonnegativeInProof_10, arithmeticIdentity_60]; exact hnn
  have T := G.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap isIntegralInProof_184 hZModIdentity_17 hnn'
  have hs0 : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hb 1) (hb 3))
  have hDistEqBy := c3Impl.trans (maxLeOne h2 hTBound_3 c1 hs0)
  have := arithmeticEqLam_2 D w δ hb hbs.eq h01Impl h23 h3
    (by rw [unfoldLeAntisymmEq_51]; exact hsbImpl) hLbImpl hDistEqBy hnn' (fun h => (T.2.1 h).2)
    (fun h => (T.2.2 h).1)
  rwa [hsy σ] at this

def withZeroMap_4 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem multiplicativeIdentity_39 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    withZeroMap_4 (a : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem primrecSuccDistinct_4 (x : Γ) (hx : x ≠ 0) :
    withZeroMap_4 x ≠ 0 ∧ logLeNatAbs (withZeroMap_4 x) = logLeNatAbs x ∧
      primrecSucc (withZeroMap_4 x) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
    rw [multiplicativeIdentity_39]
    refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩
    · unfold logLeNatAbs
      rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
        WithZero.unzero_coe]
      rfl
    · unfold primrecSucc
      rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
      simp

theorem xIdentity_211 (x : Γ) (hx : primrecSucc x = 0) : withZeroMap_4 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact map_zero _
  | coe a =>
    unfold primrecSucc at hx
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe, neg_eq_zero] at hx
    rw [multiplicativeIdentity_39]
    congr 1
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    simp only [toAdd_ofAdd, ofLex_toLex]
    exact Prod.ext rfl hx.symm

theorem monotoneInProof_75 : Monotone withZeroMap_4 := by
  intro x y h
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨hx1, hx2, hx3⟩ := primrecSuccDistinct_4 x hx
  obtain ⟨hy1, hy2, hy3Impl⟩ := primrecSuccDistinct_4 y hy
  exact xLeY_36 hx1 hy1 hx3 hy3Impl (by rw [hx2, hy2]; exact leAntisymmZeroLeLe_3 hx h)

theorem valuationMapZeroEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) :
    withZeroMap_4 (S.w d g) = S.finsuppStrictBound g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨hr, hlg, subgroupZMod_3⟩ := primrecSuccDistinct_4 _ h1
  apply le_antisymm
  · exact xLeY_36 hr h0 subgroupZMod_3 (S.hPrimrecSuccEqZero g) (by rw [hlg, S.size])
  · exact xLeY_36 h0 hr (S.hPrimrecSuccEqZero g) subgroupZMod_3 (by rw [hlg, S.size])

theorem subringIdentityIdentity_114 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  by_cases hg : g = 0
  · simp [subringIdentity, hg]
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_184 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (g h : F) :
    v (g * h * subringIdentity D (g / h) ^ 7) = v (h * g * subringIdentity D (h / g) ^ 7) := by
  rw [← inv_div g h, subringIdentityIdentity_114, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm g h]

theorem maxIdentity_138 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h01Impl : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) :
    maxCoordinateValuation w b = max (w (b 1)) (w (b 3)) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_of_le_left h01Impl
    · exact le_max_left _ _
    · exact le_max_of_le_right h23
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem valuationBound_144 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    (∀ i, ∃ j, sumIdentityUnfoldEq w u i = u j) ∧
    (sumIdentityUnfoldEq w u 0 + sumIdentityUnfoldEq w u 1 = u 0 + u 1 ∧ sumIdentityUnfoldEq w u 2 + sumIdentityUnfoldEq w u 3 = u 2 + u 3) ∧
    (∀ v : Valuation F Γ,
      v (sumIdentityUnfoldEq w u 0 * sumIdentityUnfoldEq w u 1 * subringIdentity D (sumIdentityUnfoldEq w u 0 / sumIdentityUnfoldEq w u 1) ^ 7) =
        v (u 0 * u 1 * subringIdentity D (u 0 / u 1) ^ 7) ∧
      v (sumIdentityUnfoldEq w u 2 * sumIdentityUnfoldEq w u 3 * subringIdentity D (sumIdentityUnfoldEq w u 2 / sumIdentityUnfoldEq w u 3) ^ 7) =
        v (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7)) ∧
    w (sumIdentityUnfoldEq w u 0) ≤ w (sumIdentityUnfoldEq w u 1) ∧ w (sumIdentityUnfoldEq w u 2) ≤ w (sumIdentityUnfoldEq w u 3) := by
  unfold sumIdentityUnfoldEq
  split_ifs with h1 h2 h2
  all_goals simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def]
  all_goals norm_num
  · exact ⟨⟨add_comm _ _, add_comm _ _⟩,
      fun v => ⟨by simpa using subringIdentityIdentity_184 D v (u 1) (u 0),
      by simpa using subringIdentityIdentity_184 D v (u 3) (u 2)⟩, h1.le, h2.le⟩
  · exact ⟨add_comm _ _, fun v => by simpa using subringIdentityIdentity_184 D v (u 1) (u 0), h1.le,
      not_lt.mp h2⟩
  · exact ⟨add_comm _ _, fun v => by simpa using subringIdentityIdentity_184 D v (u 3) (u 2),
      not_lt.mp h1, h2.le⟩
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem powLtOne_27 {a : Γ} (h : a < 1) (n : ℕ) : a ^ (n + 1) < 1 := by
  rw [pow_succ']
  exact mul_lt_of_lt_of_le_one h (Right.pow_le_one_of_le h.le)

theorem addLtSubringIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (Θ : Γ)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hl : lam D b ≠ 0) (h01Impl : v (b 0) ≤ v (b 1)) (h13 : v (b 1) ≤ v (b 3))
    (h2 : v 2 < 1) (hΘ : Θ ≠ 0) (hTBound_3 : Θ ≤ v 2) (c1 : Θ ≤ v (b 1 / b 3))
    (c2 : v ((b 0 + b 1) / b 3) ^ 7 ≤ max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7))
    (c3Impl : v (b 0 / b 1 * tA D b ^ 7) ≤ max (v 2 ^ 7 * Θ ^ 4 / v (b 1 / b 3) ^ 3) (Θ ^ 7)) :
    v (b 0 + b 1) < v (b 3) ∧
    v (b 0 * b 1 * subringIdentity D (b 0 / b 1) ^ 7) < v (b 1 * b 3 * subringIdentity D (b 1 / b 3) ^ 7) ∧
    v (b 2 * b 3 * subringIdentity D (b 2 / b 3) ^ 7) < v (b 1 * b 3 * subringIdentity D (b 1 / b 3) ^ 7) := by
  have hl2Impl : subringIdentity D (b 1 / b 3) ≠ 0 := hl
  have hOneIdentity_14 : 0 < v (b 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h3)
  have hZeroLtIffIdentity : 0 < Θ := zero_lt_iff.mpr hΘ
  have hOneStrictBound_2 : Θ < 1 := lt_of_le_of_lt hTBound_3 h2
  have hM : max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < Θ := by
    apply max_lt
    · have : v 2 ^ 7 * Θ ^ 3 < 1 := mul_lt_of_lt_of_le_one (powLtOne_27 h2 6)
        (Right.pow_le_one_of_le hOneStrictBound_2.le)
      calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3, mul_assoc]
        _ < Θ := mul_lt_of_lt_one_left hZeroLtIffIdentity this
    · calc Θ ^ 7 = Θ ^ 6 * Θ := pow_succ Θ 6
        _ < Θ := mul_lt_of_lt_one_left hZeroLtIffIdentity (powLtOne_27 hOneStrictBound_2 5)
  have he : v ((b 0 + b 1) / b 3) < 1 := by
    by_contra hcon
    have := one_le_pow₀ (n := 7) (not_lt.mp hcon)
    exact lt_irrefl (1 : Γ) (lt_of_le_of_lt (this.trans c2) (hM.trans hOneStrictBound_2))
  have hA : v (b 0 + b 1) < v (b 3) := by
    have : v (b 0 + b 1) = v ((b 0 + b 1) / b 3) * v (b 3) := by
      rw [← Valuation.map_mul, div_mul_cancel₀ _ h3]
    rw [this]
    exact mul_lt_of_lt_one_left hOneIdentity_14 he
  have hX1 : v (b 1 / b 3) ≤ 1 := by rw [map_div₀]; exact (div_le_one₀ hOneIdentity_14).mpr h13
  have hXPos : 0 < v (b 1 / b 3) := lt_of_lt_of_le hZeroLtIffIdentity c1
  have hrX : v (b 0 / b 1 * tA D b ^ 7) * v (b 1 / b 3) < 1 := by
    rcases le_max_iff.mp c3Impl with hr | hr
    · have varsX : 0 < v (b 1 / b 3) ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hXPos.ne')
      have hX2 : 0 < v (b 1 / b 3) ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hXPos.ne')
      have k1Impl : v (b 0 / b 1 * tA D b ^ 7) * v (b 1 / b 3) ^ 3 ≤ v 2 ^ 7 * Θ ^ 4 :=
        (le_div_iff₀ varsX).mp hr
      have k2Impl : v 2 ^ 7 * Θ ^ 4 < v (b 1 / b 3) ^ 2 := by
        have : v 2 ^ 7 * Θ ^ 2 < 1 := mul_lt_of_lt_of_le_one (powLtOne_27 h2 6)
          (Right.pow_le_one_of_le hOneStrictBound_2.le)
        calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 2 * Θ ^ 2 := by rw [mul_assoc, ← pow_add]
          _ < Θ ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hΘ)) this
          _ ≤ v (b 1 / b 3) ^ 2 := pow_le_pow_left' c1 2
      have k3 : v (b 0 / b 1 * tA D b ^ 7) * v (b 1 / b 3) * v (b 1 / b 3) ^ 2 <
          1 * v (b 1 / b 3) ^ 2 := by
        rw [one_mul, mul_assoc, ← pow_succ']
        exact lt_of_le_of_lt k1Impl k2Impl
      exact lt_of_mul_lt_mul_right' k3
    · calc v (b 0 / b 1 * tA D b ^ 7) * v (b 1 / b 3) ≤ Θ ^ 7 * 1 := mul_le_mul' hr hX1
        _ < 1 := by rw [mul_one]; exact powLtOne_27 hOneStrictBound_2 6
  have hPowBound_103 : 0 < v (b 1 * b 3 * subringIdentity D (b 1 / b 3) ^ 7) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ hl2Impl)
  refine ⟨hA, ?_, ?_⟩
  · have e : b 0 * b 1 * subringIdentity D (b 0 / b 1) ^ 7 =
        (b 0 / b 1 * tA D b ^ 7 * (b 1 / b 3)) * (b 1 * b 3 * subringIdentity D (b 1 / b 3) ^ 7) := by
      unfold tA lam
      field_simp
    rw [e, Valuation.map_mul v _ (b 1 * b 3 * subringIdentity D (b 1 / b 3) ^ 7),
      Valuation.map_mul v (b 0 / b 1 * tA D b ^ 7) (b 1 / b 3)]
    exact mul_lt_of_lt_one_left hPowBound_103 hrX
  have hb2 : b 2 = -(b 0 + b 1) + -b 3 := by linear_combination hsum
  have hv2Impl : v (b 2) = v (b 3) := by
    rw [hb2, Valuation.map_add_eq_of_lt_right v
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hA), Valuation.map_neg]
  have hRootNeValuation : b 2 ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hv2Impl
    exact h3 ((Valuation.zero_iff v).1 hv2Impl.symm)
  have hD : D (b 2 / b 3) =
      -(b 0 / b 3 * subringIdentity D (b 0 / b 1) + (b 0 + b 1) / b 3 * subringIdentity D (b 1 / b 3)) := by
    have e1 : b 2 / b 3 = -(b 0 / b 1 * (b 1 / b 3)) - b 1 / b 3 - 1 := by
      rw [hb2]; field_simp; ring
    rw [e1, map_sub, map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero]
    unfold subringIdentity
    simp only [smul_eq_mul]
    field_simp
    ring
  have hΛ : 0 < v (lam D b) ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl))
  have hCardEqMulLeMulLeft_2 : 0 < v (b 1 / b 3) * v (lam D b) ^ 7 :=
    zero_lt_iff.mpr (mul_ne_zero hXPos.ne' (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl)))
  have hDiscrIdentity_2 : v (D (b 2 / b 3)) ^ 7 < v (b 1 / b 3) * v (lam D b) ^ 7 := by
    rw [hD, Valuation.map_neg]
    rcases le_max_iff.mp (Valuation.map_add v (b 0 / b 3 * subringIdentity D (b 0 / b 1))
      ((b 0 + b 1) / b 3 * subringIdentity D (b 1 / b 3))) with h | h
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      have key : (b 0 / b 3 * subringIdentity D (b 0 / b 1)) ^ 7 = ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) *
          ((b 0 / b 1 * tA D b ^ 7) * (b 1 / b 3)) * (b 1 / b 3 * lam D b ^ 7) := by
        unfold tA
        field_simp
      have hq : v (b 0 / b 1) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h1))).mpr h01Impl
      rw [← Valuation.map_pow, key, Valuation.map_mul v (_ * _) (b 1 / b 3 * lam D b ^ 7),
        Valuation.map_mul v ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) _,
        Valuation.map_mul v (b 1 / b 3) (lam D b ^ 7), Valuation.map_pow v (lam D b),
        Valuation.map_mul v (b 0 / b 1 * tA D b ^ 7) (b 1 / b 3)]
      apply mul_lt_of_lt_one_left hCardEqMulLeMulLeft_2
      rw [mul_comm]
      refine mul_lt_of_lt_of_le_one hrX ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact mul_le_one' (Right.pow_le_one_of_le hq) (Right.pow_le_one_of_le hX1)
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      rw [Valuation.map_mul, mul_pow]
      exact MulPosStrictMono.mul_lt_mul_of_pos_right hΛ
        (lt_of_le_of_lt c2 (lt_of_lt_of_le hM c1))
  have e2 : b 2 * b 3 * subringIdentity D (b 2 / b 3) ^ 7 = (b 3 / b 2) ^ 6 * (D (b 2 / b 3) ^ 7 * b 3 ^ 2) := by
    unfold subringIdentity
    field_simp
  have e3Impl : b 1 * b 3 * subringIdentity D (b 1 / b 3) ^ 7 = (b 1 / b 3 * lam D b ^ 7) * b 3 ^ 2 := by
    unfold lam
    field_simp
  have h32 : v (b 3 / b 2) = 1 := by rw [map_div₀, hv2Impl, div_self hOneIdentity_14.ne']
  rw [e2, e3Impl, Valuation.map_mul v ((b 3 / b 2) ^ 6), Valuation.map_pow v (b 3 / b 2), h32, one_pow,
    one_mul, Valuation.map_mul, Valuation.map_mul v (b 1 / b 3 * lam D b ^ 7),
    Valuation.map_pow v (D (b 2 / b 3)), Valuation.map_mul v (b 1 / b 3),
    Valuation.map_pow v (lam D b)]
  exact MulPosStrictMono.mul_lt_mul_of_pos_right
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 (pow_ne_zero 2 h3))) hDiscrIdentity_2

theorem leSupMemUnivLe_9 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (j : Fin 4) : w (u j) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)

theorem arithmeticStrictBound_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (i j : Fin 4)
    (h01Impl : w (u 0 * u 1 * subringIdentity D (u 0 / u 1) ^ 7) < w (u i * u j * subringIdentity D (u i / u j) ^ 7))
    (h23 : w (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7) < w (u i * u j * subringIdentity D (u i / u j) ^ 7)) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  have hA : 0 < maxCoordinateValuation w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).2 (hNeInProof 0)))
    (leSupMemUnivLe_9 w u 0)
  have hinv : 0 < (maxCoordinateValuation w u ^ 2)⁻¹ := zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 2 hA.ne'))
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.LevelSeven.maxWronskianRatio
  refine lt_of_lt_of_le ?_
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  apply max_lt
  · simp only [pp]
    rw [div_eq_mul_inv _ (maxCoordinateValuation w u ^ 2), div_eq_mul_inv _ (maxCoordinateValuation w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv h01Impl
  · simp only [pp]
    rw [div_eq_mul_inv _ (maxCoordinateValuation w u ^ 2), div_eq_mul_inv _ (maxCoordinateValuation w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv h23

theorem addLtArithmetic {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hNeInProof : ∀ i, u i ≠ 0) (S : DualNumberInProof 2 K F D) (d : S.Dir) (L Θ : Γ) (hL : L ≠ 0) (hΘ : Θ ≠ 0)
    (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0) (h2 : Θ ≤ S.finsuppStrictBound 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation S.finsuppStrictBound u ∧ Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u := by
  obtain ⟨hlam, -, expInProof_149, hH2⟩ := h1
  obtain ⟨hinImpl, ⟨hSubNeSubNeZero, hAddEqValuation_3⟩, hP, hArithmeticEqLeMaxLeft, hLeMaxRightIdentity_25⟩ := valuationBound_144 D (S.w d) u
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  have hl1Impl : lam D (sumIdentityUnfoldEq (S.w d) u) ≠ 0 := fun h => hL (by rw [← hlam, h, Valuation.map_zero])
  have hl2Impl : lam D (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)) ≠ 0 := by
    have e : lam D (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)) = -lam D (sumIdentityUnfoldEq (S.w d) u) := by
      unfold lam
      rw [← subringIdentityIdentity_114, inv_div]
      rfl
    rw [e]
    exact neg_ne_zero.mpr hl1Impl
  have hsum' : sumIdentityUnfoldEq (S.w d) u 0 + sumIdentityUnfoldEq (S.w d) u 1 + sumIdentityUnfoldEq (S.w d) u 2 + sumIdentityUnfoldEq (S.w d) u 3 = 0 := by
    rw [add_assoc (sumIdentityUnfoldEq (S.w d) u 0 + sumIdentityUnfoldEq (S.w d) u 1), hSubNeSubNeZero, hAddEqValuation_3, ← add_assoc]
    exact hsum
  have key : ∀ b : Fin 4 → F, (∀ i, ∃ j, b i = u j) → lam D b ≠ 0 →
      b 0 + b 1 + b 2 + b 3 = 0 → S.w d (b 0) ≤ S.w d (b 1) → S.w d (b 3) = maxCoordinateValuation (S.w d) b →
      SubDegLowFlagData D (S.w d) (S.δ d) b Θ →
      S.finsuppStrictBound (b 0 + b 1) < S.finsuppStrictBound (b 3) ∧
      S.finsuppStrictBound (b 0 * b 1 * subringIdentity D (b 0 / b 1) ^ 7) < S.finsuppStrictBound (b 1 * b 3 * subringIdentity D (b 1 / b 3) ^ 7) ∧
      S.finsuppStrictBound (b 2 * b 3 * subringIdentity D (b 2 / b 3) ^ 7) < S.finsuppStrictBound (b 1 * b 3 * subringIdentity D (b 1 / b 3) ^ 7) := by
    intro b hbu hl hbs h01Impl h3 hH
    obtain ⟨c1, c2, c3Impl, -, -⟩ := hH h3
    have complexInProof_10 : ∀ i, b i ≠ 0 := fun i => by
      obtain ⟨j, hj⟩ := hbu i
      rw [hj]
      exact hNeInProof j
    have h13 : S.w d (b 1) ≤ S.w d (b 3) := h3 ▸ leSupMemUnivLe_9 (S.w d) b 1
    have hCardEqGcongr := monotoneInProof_75 c1
    have hAddEqBy := monotoneInProof_75 c2
    have hDistEqBy := monotoneInProof_75 c3Impl
    simp only [map_pow, map_mul, map_div₀, monotoneInProof_75.map_max,
      xIdentity_211 Θ hPrimrecSuccEqZero_11, valuationMapZeroEq_2] at hCardEqGcongr hAddEqBy hDistEqBy
    exact addLtSubringIdentity_2 D S.finsuppStrictBound b Θ hbs (complexInProof_10 0) (complexInProof_10 1) (complexInProof_10 3) hl
      (valuationMapZeroLe S d h01Impl) (valuationMapZeroLe S d h13) hw2Impl hΘ h2
      (by simpa only [map_div₀] using hCardEqGcongr) (by simpa only [map_pow, map_mul, map_div₀] using hAddEqBy)
      (by simpa only [map_pow, map_mul, map_div₀] using hDistEqBy)
  rcases le_total (S.w d (sumIdentityUnfoldEq (S.w d) u 1)) (S.w d (sumIdentityUnfoldEq (S.w d) u 3)) with hc | hc
  · obtain ⟨k1Impl, k2Impl, k3⟩ := key (sumIdentityUnfoldEq (S.w d) u) hinImpl hl1Impl hsum' hArithmeticEqLeMaxLeft
      (by rw [maxIdentity_138 (S.w d) _ hArithmeticEqLeMaxLeft hLeMaxRightIdentity_25, max_eq_right hc]) (expInProof_149)
    obtain ⟨i, hi⟩ := hinImpl 1
    obtain ⟨j, hj⟩ := hinImpl 3
    refine ⟨?_, ?_⟩
    · rw [← hSubNeSubNeZero]
      exact lt_of_lt_of_le k1Impl (hj ▸ leSupMemUnivLe_9 S.finsuppStrictBound u j)
    · apply arithmeticStrictBound_6 D S.finsuppStrictBound u hNeInProof i j
      · rw [← (hP S.finsuppStrictBound).1, ← hi, ← hj]
        exact k2Impl
      · rw [← (hP S.finsuppStrictBound).2, ← hi, ← hj]
        exact k3
  · have hnA : maxCoordinateValuation (S.w d) (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)) =
        max (S.w d (sumIdentityUnfoldEq (S.w d) u 3)) (S.w d (sumIdentityUnfoldEq (S.w d) u 1)) :=
      maxIdentity_138 (S.w d) (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)) hLeMaxRightIdentity_25 hArithmeticEqLeMaxLeft
    have hbu : ∀ i, ∃ j, existsFrameFlat (sumIdentityUnfoldEq (S.w d) u) i = u j := by
      intro i
      fin_cases i
      · exact hinImpl 2
      · exact hinImpl 3
      · exact hinImpl 0
      · exact hinImpl 1
    obtain ⟨k1Impl, k2Impl, k3⟩ := key (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)) hbu hl2Impl
      (by
        change sumIdentityUnfoldEq (S.w d) u 2 + sumIdentityUnfoldEq (S.w d) u 3 + sumIdentityUnfoldEq (S.w d) u 0 + sumIdentityUnfoldEq (S.w d) u 1 = 0
        rw [← hsum']
        ring)
      hLeMaxRightIdentity_25 (by rw [hnA, max_eq_right hc]; rfl) hH2
    change S.finsuppStrictBound (sumIdentityUnfoldEq (S.w d) u 2 + sumIdentityUnfoldEq (S.w d) u 3) < S.finsuppStrictBound (sumIdentityUnfoldEq (S.w d) u 1) at k1Impl
    change S.finsuppStrictBound (sumIdentityUnfoldEq (S.w d) u 2 * sumIdentityUnfoldEq (S.w d) u 3 * subringIdentity D (sumIdentityUnfoldEq (S.w d) u 2 / sumIdentityUnfoldEq (S.w d) u 3) ^ 7) <
      S.finsuppStrictBound (sumIdentityUnfoldEq (S.w d) u 3 * sumIdentityUnfoldEq (S.w d) u 1 * subringIdentity D (sumIdentityUnfoldEq (S.w d) u 3 / sumIdentityUnfoldEq (S.w d) u 1) ^ 7) at k2Impl
    change S.finsuppStrictBound (sumIdentityUnfoldEq (S.w d) u 0 * sumIdentityUnfoldEq (S.w d) u 1 * subringIdentity D (sumIdentityUnfoldEq (S.w d) u 0 / sumIdentityUnfoldEq (S.w d) u 1) ^ 7) <
      S.finsuppStrictBound (sumIdentityUnfoldEq (S.w d) u 3 * sumIdentityUnfoldEq (S.w d) u 1 * subringIdentity D (sumIdentityUnfoldEq (S.w d) u 3 / sumIdentityUnfoldEq (S.w d) u 1) ^ 7) at k3
    obtain ⟨i, hi⟩ := hinImpl 3
    obtain ⟨j, hj⟩ := hinImpl 1
    refine ⟨?_, ?_⟩
    · have e : u 0 + u 1 = -(sumIdentityUnfoldEq (S.w d) u 2 + sumIdentityUnfoldEq (S.w d) u 3) := by
        rw [hAddEqValuation_3]
        linear_combination hsum
      rw [e, Valuation.map_neg]
      exact lt_of_lt_of_le k1Impl (hj ▸ leSupMemUnivLe_9 S.finsuppStrictBound u j)
    · apply arithmeticStrictBound_6 D S.finsuppStrictBound u hNeInProof i j
      · rw [← (hP S.finsuppStrictBound).1, ← hi, ← hj]
        exact k3
      · rw [← (hP S.finsuppStrictBound).2, ← hi, ← hj]
        exact k2Impl

theorem oneLtArithmetic : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation (C.S y).finsuppStrictBound u ∧ Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := arithmeticLevelSeven_35.eq
    rwa [Fin.sum_univ_four] at this
  exact addLtArithmetic u hsum arithmeticLevelSeven_35.ne (C.S y) d L Θ hL hΘ hPrimrecSuccEqZero_11 h2 h1

theorem primrecSuccEqOfLex_4 (c : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (c : Γ) = -(ofLex (Multiplicative.toAdd c)).2 := by
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem primrecSuccEqZero_6 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact hx0 ▸ hx
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact hy0 ▸ hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy0
  rw [← WithZero.coe_mul, primrecSuccEqOfLex_4]
  rw [primrecSuccEqOfLex_4] at hx hy
  rw [toAdd_mul, ofLex_add, Prod.snd_add]
  omega

theorem primrecSuccEqZero_93 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, primrecSuccEqOfLex_4]; simp
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_6 ih hx

theorem primrecSuccEqZero_139 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem oneStrictBound_49 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) : S.finsuppStrictBound 2 < 1 := by
  have := S.small
  simpa using this

theorem mBound_36 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : primrecSucc M = 0)
    (h : S.w d g ≤ M) : S.finsuppStrictBound g ≤ M := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hM0Impl : M ≠ 0 := fun h0 => hgd (le_antisymm (h0 ▸ h) zero_le)
  apply xLeY_36 ((Valuation.ne_zero_iff _).2 hg) hM0Impl (S.hPrimrecSuccEqZero g) hM
  rw [← S.size d g]
  exact leAntisymmZeroLeLe_3 hgd h

theorem mBound_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : primrecSucc M = 0)
    (h : M ≤ S.w d g) : M ≤ S.finsuppStrictBound g := by
  by_cases hM0Impl : M = 0
  · rw [hM0Impl]; exact zero_le
  have hg : g ≠ 0 := fun hg =>
    hM0Impl (le_antisymm (by rw [hg, Valuation.map_zero] at h; exact h) zero_le)
  apply xLeY_36 hM0Impl ((Valuation.ne_zero_iff _).2 hg) hM (S.hPrimrecSuccEqZero g)
  rw [← S.size d g]
  exact leAntisymmZeroLeLe_3 hM0Impl h

theorem mIdentity_60 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : primrecSucc M = 0)
    (h : S.w d g = M) : S.finsuppStrictBound g = M :=
  le_antisymm (mBound_36 S d hM h.le) (mBound_34 S d hM h.ge)

theorem constMapOfNatEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have h := S.const d 2
  rw [map_ofNat] at h
  exact (mIdentity_60 S d h rfl).symm

theorem maxIdentity_261 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordinateValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  simp [maxCoordinateValuation, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem unfoldSwapApplyOfNeOfNeLt {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w u 0 = (if w (u 1) < w (u 0) then u 1 else u 0) ∧
    sumIdentityUnfoldEq w u 1 = (if w (u 1) < w (u 0) then u 0 else u 1) ∧
    sumIdentityUnfoldEq w u 2 = (if w (u 3) < w (u 2) then u 3 else u 2) ∧
    sumIdentityUnfoldEq w u 3 = (if w (u 3) < w (u 2) then u 2 else u 3) := by
  unfold sumIdentityUnfoldEq
  split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem symbolEq {F : Type} (a : Fin 4 → F) :
    existsFrameFlat a 0 = a 2 ∧ existsFrameFlat a 1 = a 3 ∧ existsFrameFlat a 2 = a 0 ∧ existsFrameFlat a 3 = a 1 := by
  simp [existsFrameFlat]

theorem maxIdentity_72 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (sumIdentityUnfoldEq w u 1) = max (w (u 0)) (w (u 1)) := by
  rw [(unfoldSwapApplyOfNeOfNeLt w u).2.1]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem maxIdentity_115 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (sumIdentityUnfoldEq w u 3) = max (w (u 2)) (w (u 3)) := by
  rw [(unfoldSwapApplyOfNeOfNeLt w u).2.2.2]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem notLtLe_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (sumIdentityUnfoldEq w u 0) ≤ w (sumIdentityUnfoldEq w u 1) := by
  obtain ⟨e0, e1, -, -⟩ := unfoldSwapApplyOfNeOfNeLt w u
  rw [e0, e1]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem notLtLe_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (sumIdentityUnfoldEq w u 2) ≤ w (sumIdentityUnfoldEq w u 3) := by
  obtain ⟨-, -, e2, e3Impl⟩ := unfoldSwapApplyOfNeOfNeLt w u
  rw [e2, e3Impl]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem addIdentity_864 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w u 0 + sumIdentityUnfoldEq w u 1 = u 0 + u 1 ∧ sumIdentityUnfoldEq w u 2 + sumIdentityUnfoldEq w u 3 = u 2 + u 3 := by
  obtain ⟨e0, e1, e2, e3Impl⟩ := unfoldSwapApplyOfNeOfNeLt w u
  rw [e0, e1, e2, e3Impl]
  constructor <;> split_ifs <;> ring

theorem valueNeZero_368 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hNeInProof : ∀ i, u i ≠ 0) (i : Fin 4) : sumIdentityUnfoldEq w u i ≠ 0 := by
  simp only [sumIdentityUnfoldEq, Function.comp]
  exact hNeInProof _

theorem maxIdentity_92 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    maxCoordinateValuation w (sumIdentityUnfoldEq w u) = max (w (sumIdentityUnfoldEq w u 1)) (w (sumIdentityUnfoldEq w u 3)) ∧
    maxCoordinateValuation w (existsFrameFlat (sumIdentityUnfoldEq w u)) = max (w (sumIdentityUnfoldEq w u 3)) (w (sumIdentityUnfoldEq w u 1)) := by
  obtain ⟨a0, a1, a2, a3⟩ := symbolEq (sumIdentityUnfoldEq w u)
  rw [maxIdentity_261, maxIdentity_261, a0, a1, a2, a3,
    max_eq_right (notLtLe_2 w u), max_eq_right (notLtLe_3 w u)]
  exact ⟨rfl, rfl⟩

theorem maxIdentity_244 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    S.finsuppStrictBound (sumIdentityUnfoldEq (S.w d) u 1) = max (S.finsuppStrictBound (u 0)) (S.finsuppStrictBound (u 1)) ∧
    S.finsuppStrictBound (sumIdentityUnfoldEq (S.w d) u 3) = max (S.finsuppStrictBound (u 2)) (S.finsuppStrictBound (u 3)) := by
  obtain ⟨-, e1, -, e3Impl⟩ := unfoldSwapApplyOfNeOfNeLt (S.w d) u
  rw [e1, e3Impl]
  constructor
  · split_ifs with h
    · exact (max_eq_left (valuationMapZeroLe S d h.le)).symm
    · exact (max_eq_right (valuationMapZeroLe S d (not_lt.1 h))).symm
  · split_ifs with h
    · exact (max_eq_left (valuationMapZeroLe S d h.le)).symm
    · exact (max_eq_right (valuationMapZeroLe S d (not_lt.1 h))).symm

theorem subringIdentityIdentity_217 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem subringIdentityLtL_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (L Θ : Γ)
    (hNeInProof : ∀ i, a i ≠ 0) (hL : L ≠ 0) (hIcoMembership_2 : primrecSucc L = 0) (h2 : Θ ≤ S.finsuppStrictBound 2)
    (h23 : S.w d (a 2) ≤ S.w d (a 3)) (hs : S.w d (a 0 + a 1) < maxCoordinateValuation (S.w d) a)
    (hH : SubDegLowFlagData D (S.w d) (S.δ d) a Θ) (hlam : S.w d (lam D a) = L)
    (hdist : S.w d (a 0) ≠ S.w d (a 1)) (valuationInProof_93 : S.finsuppStrictBound (a 0) = S.finsuppStrictBound (a 1)) :
    S.finsuppStrictBound (subringIdentity D (a 0 / a 1)) < L := by
  have hsum : S.w d (a 0 + a 1) = max (S.w d (a 0)) (S.w d (a 1)) :=
    Valuation.map_add_of_distinct_val _ hdist
  have hfull : S.w d (a 3) = maxCoordinateValuation (S.w d) a := by
    rw [maxIdentity_261] at hs ⊢
    rw [hsum, max_eq_right h23] at hs
    rw [max_eq_right h23]
    rcases lt_max_iff.1 hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact (max_eq_right h.le).symm
  obtain ⟨c1, -, c3Impl, -⟩ := hH hfull
  have hsmImpl := oneStrictBound_49 S
  have hOneStrictBound_2 : Θ ≤ 1 := h2.trans hsmImpl.le
  have hs0 : S.w d (a 1 / a 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hb : S.w d (a 0 / a 1 * tA D a ^ 7) ≤ S.w d (2 ^ 7) := by
    refine c3Impl.trans (max_le ?_ ?_)
    · rw [map_pow, mul_div_assoc]
      refine (mul_le_mul_right ?_ _).trans (mul_one _).le
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hs0)), one_mul]
      calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
        _ ≤ Θ ^ 3 * 1 := mul_le_mul_right hOneStrictBound_2 _
        _ = Θ ^ 3 := mul_one _
        _ ≤ _ := pow_le_pow_left' c1 3
    · rw [map_pow, constMapOfNatEq_2]
      exact pow_le_pow_left' h2 7
  have h0 := valuationMapZeroLe S d hb
  have hLamNonneg_2 : S.finsuppStrictBound (lam D a) = L := mIdentity_60 S d hIcoMembership_2 hlam
  have hq : S.finsuppStrictBound (a 0 / a 1) = 1 := by
    rw [map_div₀, valuationInProof_93, div_self ((Valuation.ne_zero_iff _).2 (hNeInProof 1))]
  rw [map_mul, hq, one_mul, map_pow, map_pow, tA, map_div₀, hLamNonneg_2] at h0
  have h7 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h0
  by_contra hc
  have h1 : 1 ≤ S.finsuppStrictBound (subringIdentity D (a 0 / a 1)) / L := by
    rw [le_div_iff₀ (zero_lt_iff.2 hL), one_mul]
    exact not_lt.1 hc
  exact absurd (h1.trans h7) (not_le.2 hsmImpl)

theorem subringIdentityIdentity_62 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g / h) = -subringIdentity D (h / g) := by
  rw [subringIdentityIdentity_217 hg hh, subringIdentityIdentity_217 hh hg]
  ring

theorem subringIdentityStrictBound_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (hNeInProof : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (hIcoMembership_2 : primrecSucc L = 0)
    (h2 : Θ ≤ S.finsuppStrictBound 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.finsuppStrictBound (subringIdentity D (sumIdentityUnfoldEq S.finsuppStrictBound u 1 / sumIdentityUnfoldEq (S.w d) u 1)) < L ∧
      S.finsuppStrictBound (subringIdentity D (sumIdentityUnfoldEq S.finsuppStrictBound u 3 / sumIdentityUnfoldEq (S.w d) u 3)) < L := by
  obtain ⟨hl, hs, boundedDegree_138, hAnalyticOnNhdEqIsOpenBall⟩ := h1
  have complexInProof_10 := valueNeZero_368 (S.w d) u hNeInProof
  obtain ⟨hb01, hnnInProof_2⟩ := addIdentity_864 (S.w d) u
  obtain ⟨hnb, hna⟩ := maxIdentity_92 (S.w d) u
  have hnuImpl : maxCoordinateValuation (S.w d) u = max (S.w d (sumIdentityUnfoldEq (S.w d) u 1)) (S.w d (sumIdentityUnfoldEq (S.w d) u 3)) := by
    rw [maxIdentity_261, maxIdentity_72, maxIdentity_115]
  obtain ⟨c0, c1, c2, c3Impl⟩ := unfoldSwapApplyOfNeOfNeLt S.finsuppStrictBound u
  obtain ⟨e0, e1, e2, e3Impl⟩ := unfoldSwapApplyOfNeOfNeLt (S.w d) u
  obtain ⟨a0, a1, a2, a3⟩ := symbolEq (sumIdentityUnfoldEq (S.w d) u)
  have hom1 : subringIdentity D (1 : F) = 0 := by simp [subringIdentity]
  have hpos : (0 : Γ) < L := zero_lt_iff.2 hL
  constructor
  · rw [c1, e1]
    by_cases h0 : S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) <;> by_cases hd : S.w d (u 1) < S.w d (u 0)
    · rw [if_pos h0, if_pos hd, div_self (hNeInProof 0), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (valuationMapZeroLe S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have ht := subringIdentityLtL_3 S d (sumIdentityUnfoldEq (S.w d) u) L Θ complexInProof_10 hL hIcoMembership_2 h2
        (notLtLe_3 (S.w d) u) (by rw [hb01, hnb, ← hnuImpl]; exact hs) boundedDegree_138 hl
        (by rw [e0, e1, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [e0, e1, if_pos hd, if_pos hd]
            exact le_antisymm (valuationMapZeroLe S d hd.le) (not_lt.1 h0))
      rwa [e0, e1, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (hNeInProof 1), hom1, Valuation.map_zero]; exact hpos
  · rw [c3Impl, e3Impl]
    by_cases h0 : S.finsuppStrictBound (u 3) < S.finsuppStrictBound (u 2) <;> by_cases hd : S.w d (u 3) < S.w d (u 2)
    · rw [if_pos h0, if_pos hd, div_self (hNeInProof 2), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (valuationMapZeroLe S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have hane : ∀ i, existsFrameFlat (sumIdentityUnfoldEq (S.w d) u) i ≠ 0 := by
        intro i
        fin_cases i
        · exact a0 ▸ complexInProof_10 2
        · exact a1 ▸ complexInProof_10 3
        · exact a2 ▸ complexInProof_10 0
        · exact a3 ▸ complexInProof_10 1
      have hlam : S.w d (lam D (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u))) = L := by
        rw [← hl]
        simp only [lam]
        rw [a1, a3, subringIdentityIdentity_62 (complexInProof_10 3) (complexInProof_10 1), Valuation.map_neg]
      have ht := subringIdentityLtL_3 S d (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)) L Θ hane hL hIcoMembership_2 h2
        (by rw [a2, a3]; exact notLtLe_2 (S.w d) u)
        (by rw [a0, a1, hnnInProof_2, hsum, Valuation.map_neg, hna, max_comm, ← hnuImpl]; exact hs) hAnalyticOnNhdEqIsOpenBall hlam
        (by rw [a0, a1, e2, e3Impl, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [a0, a1, e2, e3Impl, if_pos hd, if_pos hd]
            exact le_antisymm (valuationMapZeroLe S d hd.le) (not_lt.1 h0))
      rwa [a0, a1, e2, e3Impl, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (hNeInProof 3), hom1, Valuation.map_zero]; exact hpos

theorem lamEqL_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (hNeInProof : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (hIcoMembership_2 : primrecSucc L = 0)
    (h2 : Θ ≤ S.finsuppStrictBound 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.finsuppStrictBound (lam D (sumIdentityUnfoldEq S.finsuppStrictBound u)) = L := by
  obtain ⟨hx, hy⟩ := subringIdentityStrictBound_8 S d u L Θ hNeInProof hsum hL hIcoMembership_2 h2 h1
  have hlb : S.finsuppStrictBound (lam D (sumIdentityUnfoldEq (S.w d) u)) = L := mIdentity_60 S d hIcoMembership_2 h1.1
  have complexInProof_10 := valueNeZero_368 (S.w d) u hNeInProof
  have hcneImpl := valueNeZero_368 S.finsuppStrictBound u hNeInProof
  have key : lam D (sumIdentityUnfoldEq S.finsuppStrictBound u) = lam D (sumIdentityUnfoldEq (S.w d) u) +
      (subringIdentity D (sumIdentityUnfoldEq S.finsuppStrictBound u 1 / sumIdentityUnfoldEq (S.w d) u 1) - subringIdentity D (sumIdentityUnfoldEq S.finsuppStrictBound u 3 / sumIdentityUnfoldEq (S.w d) u 3)) := by
    simp only [lam]
    rw [subringIdentityIdentity_217 (hcneImpl 1) (hcneImpl 3), subringIdentityIdentity_217 (complexInProof_10 1) (complexInProof_10 3),
      subringIdentityIdentity_217 (hcneImpl 1) (complexInProof_10 1), subringIdentityIdentity_217 (hcneImpl 3) (complexInProof_10 3)]
    ring
  rw [key, Valuation.map_add_eq_of_lt_left _ ?_, hlb]
  rw [hlb]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem ltOrGeLeAntisymmLe {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (x1 powBoundInProof_2 y1Impl hRLeY : F) (Θ : Γ)
    (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0) (h2 : Θ ≤ S.finsuppStrictBound 2) (hx3 : powBoundInProof_2 ≠ 0) (e1 : S.finsuppStrictBound x1 = S.finsuppStrictBound y1Impl)
    (e3Impl : S.finsuppStrictBound powBoundInProof_2 = S.finsuppStrictBound hRLeY) (hd : S.w d hRLeY = max (S.w d y1Impl) (S.w d hRLeY) → Θ ≤ S.w d (y1Impl / hRLeY))
    (hc : S.finsuppStrictBound powBoundInProof_2 = max (S.finsuppStrictBound x1) (S.finsuppStrictBound powBoundInProof_2)) : Θ ≤ S.finsuppStrictBound (x1 / powBoundInProof_2) := by
  rcases lt_or_ge (S.w d hRLeY) (S.w d y1Impl) with h | h
  · have h' := valuationMapZeroLe S d h.le
    have heq : S.finsuppStrictBound x1 = S.finsuppStrictBound powBoundInProof_2 :=
      le_antisymm ((le_max_left _ _).trans hc.ge) (by rw [e1, e3Impl]; exact h')
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hx3)]
    exact h2.trans (oneStrictBound_49 S).le
  · have := mBound_34 S d hPrimrecSuccEqZero_11 (hd (max_eq_right h).symm)
    rw [map_div₀, e1, e3Impl, ← map_div₀]
    exact this

theorem powLeM_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (s r t x : F) (M : Γ)
    (hM : primrecSucc M = 0) (hd : S.w d (s / r) ^ 7 ≤ M) (hs : S.finsuppStrictBound t = S.finsuppStrictBound s) (hr : S.finsuppStrictBound x = S.finsuppStrictBound r) :
    S.finsuppStrictBound (t / x) ^ 7 ≤ M := by
  rw [map_div₀, hs, hr, ← map_div₀, ← map_pow]
  exact mBound_36 S d hM (by rw [map_pow]; exact hd)

theorem maxIdentity_86 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (hNeInProof : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0)
    (h2 : Θ ≤ S.finsuppStrictBound 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    ∀ b ∈ [sumIdentityUnfoldEq S.finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)], S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound b →
      Θ ≤ S.finsuppStrictBound (b 1 / b 3) ∧ S.finsuppStrictBound ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  obtain ⟨-, -, boundedDegree_138, hAnalyticOnNhdEqIsOpenBall⟩ := h1
  have hcneImpl := valueNeZero_368 S.finsuppStrictBound u hNeInProof
  obtain ⟨symbolInProof_7, hPowEqPowLePowRight_16⟩ := addIdentity_864 S.finsuppStrictBound u
  obtain ⟨hb01, hnnInProof_2⟩ := addIdentity_864 (S.w d) u
  obtain ⟨hnb, hna⟩ := maxIdentity_92 (S.w d) u
  obtain ⟨hnc, hnca⟩ := maxIdentity_92 S.finsuppStrictBound u
  obtain ⟨a0, a1, a2, a3⟩ := symbolEq (sumIdentityUnfoldEq (S.w d) u)
  obtain ⟨pairIdentity, f1, f2, f3Impl⟩ := symbolEq (sumIdentityUnfoldEq S.finsuppStrictBound u)
  obtain ⟨g1, continuousLinearMapInProof⟩ := maxIdentity_244 S d u
  have k1Impl := maxIdentity_72 S.finsuppStrictBound u
  have k3 := maxIdentity_115 S.finsuppStrictBound u
  have hM : primrecSucc (max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4) (Θ ^ 7)) = 0 :=
    primrecSuccEqZero_139 (primrecSuccEqZero_6 (primrecSuccEqZero_93 (S.hPrimrecSuccEqZero 2) 7)
      (primrecSuccEqZero_93 hPrimrecSuccEqZero_11 4)) (primrecSuccEqZero_93 hPrimrecSuccEqZero_11 7)
  have h23 : S.finsuppStrictBound (u 2 + u 3) = S.finsuppStrictBound (u 0 + u 1) := by rw [hsum, Valuation.map_neg]
  have hnuImpl : maxCoordinateValuation S.finsuppStrictBound u = max (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u 1)) (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u 3)) := by
    rw [maxIdentity_261, k1Impl, k3]
  have hD : ∃ s r : F, S.finsuppStrictBound s = S.finsuppStrictBound (u 0 + u 1) ∧ S.finsuppStrictBound r = maxCoordinateValuation S.finsuppStrictBound u ∧
      S.w d (s / r) ^ 7 ≤ max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
    rw [← constMapOfNatEq_2 S d]
    rcases le_total (S.w d (sumIdentityUnfoldEq (S.w d) u 1)) (S.w d (sumIdentityUnfoldEq (S.w d) u 3)) with h | h
    · refine ⟨_, _, by rw [hb01], ?_, (boundedDegree_138 (by rw [hnb, max_eq_right h])).2.1⟩
      have h' := valuationMapZeroLe S d h
      rw [hnuImpl, k1Impl, k3, ← g1, ← continuousLinearMapInProof, max_eq_right h']
    · refine ⟨_, _, by rw [a0, a1, hnnInProof_2, h23], ?_, (hAnalyticOnNhdEqIsOpenBall (by rw [a3, hna, max_eq_right h])).2.1⟩
      have h' := valuationMapZeroLe S d h
      rw [a3, hnuImpl, k1Impl, k3, ← g1, ← continuousLinearMapInProof, max_eq_left h']
  obtain ⟨s, r, hs, hr, hsr⟩ := hD
  intro b hb coeffInProof_53
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨?_, powLeM_12 S d s r _ _ _ hM hsr (by rw [symbolInProof_7, hs])
      (by rw [coeffInProof_53, hr, hnc, hnuImpl])⟩
    refine ltOrGeLeAntisymmLe S d _ _ (sumIdentityUnfoldEq (S.w d) u 1) (sumIdentityUnfoldEq (S.w d) u 3) Θ hPrimrecSuccEqZero_11 h2 (hcneImpl 3)
      (by rw [k1Impl, g1]) (by rw [k3, continuousLinearMapInProof]) (fun h => (boundedDegree_138 (by rw [hnb]; exact h)).1) (coeffInProof_53.trans hnc)
  · refine ⟨?_, powLeM_12 S d s r _ _ _ hM hsr (by rw [pairIdentity, f1, hPowEqPowLePowRight_16, h23, hs])
      (by rw [coeffInProof_53, hr, hnca, hnuImpl]; exact max_comm _ _)⟩
    rw [f1, f3Impl]
    refine ltOrGeLeAntisymmLe S d _ _ (sumIdentityUnfoldEq (S.w d) u 3) (sumIdentityUnfoldEq (S.w d) u 1) Θ hPrimrecSuccEqZero_11 h2 (hcneImpl 1)
      (by rw [k3, continuousLinearMapInProof]) (by rw [k1Impl, g1])
      (fun h => by have := (hAnalyticOnNhdEqIsOpenBall (by rw [a3, hna]; exact h)).1; rwa [a1, a3] at this)
      (by have h := coeffInProof_53.trans hnca; rwa [f3Impl] at h)

theorem oneEqMax_2 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).finsuppStrictBound (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) = L ∧
      ∀ b ∈ [sumIdentityUnfoldEq (C.S y).finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)], (C.S y).finsuppStrictBound (b 3) = maxCoordinateValuation (C.S y).finsuppStrictBound b →
        Θ ≤ (C.S y).finsuppStrictBound (b 1 / b 3) ∧ (C.S y).finsuppStrictBound ((b 0 + b 1) / b 3) ^ 7 ≤ max ((C.S y).finsuppStrictBound 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := arithmeticLevelSeven_35.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  exact ⟨lamEqL_4 (C.S y) d u L Θ arithmeticLevelSeven_35.ne hsum hL hIcoMembership_2 h2 h1,
    maxIdentity_86 (C.S y) d u L Θ arithmeticLevelSeven_35.ne hsum hPrimrecSuccEqZero_11 h2 h1⟩

def withZeroMap_2 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext
        · rfl
        · simp }

theorem multiplicativeIdentity_27 {γ : Γ} (h : γ ≠ 0) :
    withZeroMap_2 γ =
      ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [← WithZero.coe_unzero h]
  unfold withZeroMap_2 logLeNatAbs
  rw [WithZero.map'_coe, dif_neg h]
  rfl

theorem monotoneInProof_67 : Monotone withZeroMap_2 := by
  intro a b hab
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_le'
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) zero_le')
  have hl := leAntisymmZeroLeLe_3 ha hab
  rw [multiplicativeIdentity_27 ha, multiplicativeIdentity_27 hb, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases hl.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem mapZeroUnfoldEq {γ : Γ} (h : primrecSucc γ = 0) : withZeroMap_2 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [multiplicativeIdentity_27 h0]
  unfold logLeNatAbs
  unfold primrecSucc at h
  rw [dif_neg h0, neg_eq_zero] at h
  rw [dif_neg h0]
  conv_rhs => rw [← WithZero.coe_unzero h0]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · rfl
  · exact h.symm

theorem maxIdentity_195 (a b : Γ) :
    withZeroMap_2 (max a b) = max (withZeroMap_2 a) (withZeroMap_2 b) :=
  monotoneInProof_67.map_max

theorem valuationMapZeroEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) :
    withZeroMap_2 (S.w d g) = S.finsuppStrictBound g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h2 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  rw [← mapZeroUnfoldEq (S.hPrimrecSuccEqZero g), multiplicativeIdentity_27 h1,
    multiplicativeIdentity_27 h2, S.size]

theorem subringIdentityEqMul_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    subringIdentity D (a / b) = (D a * b - a * D b) / (a * b) := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_81 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : subringIdentity D (b / a) = -subringIdentity D (a / b) := by
  rw [subringIdentityEqMul_4 D hb ha, subringIdentityEqMul_4 D ha hb]
  field_simp
  ring

theorem lamIdentity_61 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : Fin 4 → F) (h1 : x 1 ≠ 0) (h3 : x 3 ≠ 0) :
    lam D (existsFrameFlat x) = -lam D x := by
  unfold lam
  exact subringIdentityIdentity_81 D h1 h3

theorem xIdentity_155 {F : Type} (x : Fin 4 → F) : existsFrameFlat (existsFrameFlat x) = x := by
  funext i
  fin_cases i <;> rfl

theorem finCasesSwapApplyDefEq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w (existsFrameFlat u) = existsFrameFlat (sumIdentityUnfoldEq w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sumIdentityUnfoldEq, existsFrameFlat, h1, h2, swap_apply_def]

theorem maxIdentity_230 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    maxCoordinateValuation w v = max (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · have h : ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem unfoldLeAntisymmEq_44 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (v ∘ σ) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem unfoldEquivEq_4 {F : Type} [Field F] (w w' : Valuation F Γ) (v : Fin 4 → F) :
    maxCoordinateValuation w (sumIdentityUnfoldEq w' v) = maxCoordinateValuation w v := by
  unfold sumIdentityUnfoldEq
  rw [← Equiv.Perm.coe_mul]
  exact unfoldLeAntisymmEq_44 w v _

theorem maxIdentityMaxCommEq_6 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat v) = maxCoordinateValuation w v := by
  rw [maxIdentity_230, maxIdentity_230]
  exact max_comm _ _

theorem valueNeZero_345 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (h : ∀ i, v i ≠ 0) (i : Fin 4) : sumIdentityUnfoldEq w v i ≠ 0 := by
  unfold sumIdentityUnfoldEq
  exact h _

theorem valuationMapAddEqOfLtRightEq_2 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  have e : b = (a + b) + -a := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem absurdNotLtLt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (valuationMapZeroLe S d (not_lt.1 hc)) (not_le.2 hgh)

theorem leAntisymmLeSupEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (v : Fin 4 → F) (i : Fin 4)
    (h : S.w d (v i) = maxCoordinateValuation (S.w d) v) : S.finsuppStrictBound (v i) = maxCoordinateValuation S.finsuppStrictBound v := by
  apply le_antisymm (Finset.le_sup (f := fun i => S.finsuppStrictBound (v i)) (Finset.mem_univ i))
  refine Finset.sup_le fun j _ => valuationMapZeroLe S d ?_
  rw [h]
  exact Finset.le_sup (f := fun i => S.w d (v i)) (Finset.mem_univ j)

theorem maxLtOne {A2 Θ X : Γ} (hΘ : Θ ≠ 0) (hTBound_3 : Θ ≤ A2) (h2 : A2 < 1)
    (hX : Θ ≤ X) : max (A2 ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7) < 1 := by
  have hPowEqHc : 0 < Θ := zero_lt_iff.2 hΘ
  have hOneStrictBound_2 : Θ < 1 := lt_of_le_of_lt hTBound_3 h2
  have hUnderIdentity : 0 < X ^ 3 := pow_pos (lt_of_lt_of_le hPowEqHc hX) 3
  apply max_lt
  · rw [div_lt_one₀ hUnderIdentity]
    have h7 : A2 ^ 7 ≤ 1 := pow_le_one₀ zero_le h2.le
    calc A2 ^ 7 * Θ ^ 4 = (A2 ^ 7 * Θ) * Θ ^ 3 := by rw [mul_assoc, ← pow_succ']
      _ < Θ ^ 3 := mul_lt_of_lt_one_left (pow_pos hPowEqHc 3)
          (lt_of_le_of_lt (mul_le_of_le_one_left zero_le h7) hOneStrictBound_2)
      _ ≤ X ^ 3 := pow_le_pow_left₀ zero_le hX 3
  · exact pow_lt_one₀ zero_le hOneStrictBound_2 (by norm_num)

theorem maxBound_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (Θ : Γ)
    (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0) (hH : SubDegLowFlagData D (S.w d) (S.δ d) b Θ) (coeffInProof_53 : S.w d (b 3) = maxCoordinateValuation (S.w d) b) :
    Θ ≤ S.finsuppStrictBound (b 1 / b 3) ∧ S.finsuppStrictBound ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      S.finsuppStrictBound (b 0 / b 1 * tA D b ^ 7) ≤ max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4 / S.finsuppStrictBound (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  obtain ⟨h1, h2, h3, -⟩ := hH coeffInProof_53
  have hw := valuationMapZeroEq_3 S d
  have hCarrierBound := mapZeroUnfoldEq hPrimrecSuccEqZero_11
  refine ⟨?_, ?_, ?_⟩
  · have := monotoneInProof_67 h1
    rwa [hCarrierBound, hw] at this
  · have := monotoneInProof_67 h2
    simp only [maxIdentity_195, map_div₀, map_mul, map_pow, hw, hCarrierBound] at this
    simpa only [map_mul, map_pow, map_div₀] using this
  · have := monotoneInProof_67 h3
    simp only [maxIdentity_195, map_div₀, map_mul, map_pow, hw, hCarrierBound] at this
    simpa only [map_mul, map_pow, map_div₀] using this

theorem powLeM_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' : Fin 4 → F) (h0 : b' 0 = b 1)
    (h1 : b' 1 = b 0) (h3 : b' 3 = b 3) (hb : ∀ i, b i ≠ 0) (valuationInProof_93 : w (b 0) = w (b 1))
    (hlam : lam D b' ≠ 0) {M : Γ} (hM : M < 1) (h : w (b' 0 / b' 1 * tA D b' ^ 7) ≤ M) :
    w (b 0 / b 1 * tA D b ^ 7) ≤ M := by
  unfold tA lam at *
  simp only [h0, h1, h3] at h hlam
  have hx : subringIdentity D (b 1 / b 0) = -subringIdentity D (b 0 / b 1) := subringIdentityIdentity_81 D (hb 0) (hb 1)
  have hxy : subringIdentity D (b 0 / b 3) = subringIdentity D (b 0 / b 1) + subringIdentity D (b 1 / b 3) := by
    rw [subringIdentityEqMul_4 D (hb 0) (hb 3), subringIdentityEqMul_4 D (hb 0) (hb 1),
      subringIdentityEqMul_4 D (hb 1) (hb 3)]
    have := hb 0
    have := hb 1
    have := hb 3
    field_simp
    ring
  rw [hx, hxy] at h
  rw [hxy] at hlam
  have hw01 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, valuationInProof_93, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  have hLeRflIdentity_13 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, valuationInProof_93, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  rw [map_mul, hLeRflIdentity_13, one_mul, map_pow] at h
  rw [map_mul, hw01, one_mul, map_pow]
  generalize subringIdentity D (b 0 / b 1) = x at h hlam ⊢
  generalize subringIdentity D (b 1 / b 3) = y at h hlam ⊢
  have hlt : w (-x / (x + y)) < 1 := by
    by_contra hc
    exact absurd (lt_of_le_of_lt (le_trans (one_le_pow₀ (not_lt.1 hc)) h) hM) (lt_irrefl _)
  have hpos : 0 < w (x + y) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hlam)
  rw [map_div₀, Valuation.map_neg, div_lt_one₀ hpos] at hlt
  have hy : w y = w (x + y) := by
    have e : y = (x + y) + -x := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
    congr 1
    ring
  have heq : w (x / y) = w (-x / (x + y)) := by
    rw [map_div₀, map_div₀, Valuation.map_neg, hy]
  rw [heq]
  exact h

theorem addIdentity_958 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (p q : F) (hp : p ≠ 0) (hq : q ≠ 0) (hr : -1 - q * (1 + p) ≠ 0)
    (hAdjoinMembership_3 : D q ≠ 0) :
    D (-1 - q * (1 + p)) / (-1 - q * (1 + p)) / -(D q / q) * (-1 - q * (1 + p)) =
      q * (1 + p) + q * p * (D p / p / (D q / q)) := by
  have hD : D (-1 - q * (1 + p)) = -(D q * (1 + p) + q * D p) := by
    simp only [map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero, map_add,
      smul_eq_mul]
    ring
  rw [hD]
  generalize -1 - q * (1 + p) = r at hr ⊢
  field_simp

theorem powLeM_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (hvImpl : ∀ i, v i ≠ 0) (h0 : w (v 0) = w (v 3))
    (h1 : w (v 1) = w (v 3)) (h2 : w (v 2) = w (v 3)) {M : Γ}
    (hA : w (v 0 / v 1 * tA D v ^ 7) ≤ M) (hE : w ((v 0 + v 1) / v 3) ^ 7 ≤ M) :
    w (existsFrameFlat v 0 / existsFrameFlat v 1 * tA D (existsFrameFlat v) ^ 7) ≤ M := by
  have e0 : existsFrameFlat v 0 = v 2 := rfl
  have e1 : existsFrameFlat v 1 = v 3 := rfl
  have e3Impl : existsFrameFlat v 3 = v 1 := rfl
  have hPowIdentity_11 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (hvImpl 3)
  have hw01 : w (v 0 / v 1) = 1 := by rw [map_div₀, h0, h1, div_self hPowIdentity_11]
  have hMapDivIdentity_13 : w (v 0 / v 3) = 1 := by rw [map_div₀, h0, div_self hPowIdentity_11]
  have hMapDivIdentity_3 : w (v 2 / v 3) = 1 := by rw [map_div₀, h2, div_self hPowIdentity_11]
  unfold tA lam at hA ⊢
  rw [e0, e1, e3Impl]
  rw [map_mul, hw01, one_mul, map_pow] at hA
  rw [map_mul, hMapDivIdentity_3, one_mul, map_pow]
  by_cases hl : subringIdentity D (v 1 / v 3) = 0
  · rw [subringIdentityIdentity_81 D (hvImpl 1) (hvImpl 3), hl, neg_zero, div_zero, Valuation.map_zero,
      zero_pow (by norm_num)]
    exact zero_le
  have key : subringIdentity D (v 2 / v 3) / subringIdentity D (v 3 / v 1) * (v 2 / v 3) =
      (v 0 + v 1) / v 3 + v 0 / v 3 * (subringIdentity D (v 0 / v 1) / subringIdentity D (v 1 / v 3)) := by
    have := hvImpl 0
    have := hvImpl 1
    have := hvImpl 3
    have hv2Impl : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hsum
    have hr : v 2 / v 3 = -1 - v 1 / v 3 * (1 + v 0 / v 1) := by
      rw [hv2Impl]
      field_simp
      ring
    have he : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
      field_simp
      ring
    have hAddNeZero_2 : v 0 / v 3 = v 1 / v 3 * (v 0 / v 1) := by
      field_simp
    have hr0 : -1 - v 1 / v 3 * (1 + v 0 / v 1) ≠ 0 := hr ▸ div_ne_zero (hvImpl 2) (hvImpl 3)
    have hAdjoinMembership_3 : D (v 1 / v 3) ≠ 0 := fun h => hl (by unfold subringIdentity; rw [h, zero_div])
    rw [subringIdentityIdentity_81 D (hvImpl 1) (hvImpl 3), he, hAddNeZero_2]
    unfold subringIdentity
    rw [hr]
    exact addIdentity_958 D _ _ (div_ne_zero (hvImpl 0) (hvImpl 1)) (div_ne_zero (hvImpl 1) (hvImpl 3)) hr0 hAdjoinMembership_3
  have hT : w (subringIdentity D (v 2 / v 3) / subringIdentity D (v 3 / v 1)) ≤
      max (w ((v 0 + v 1) / v 3)) (w (subringIdentity D (v 0 / v 1) / subringIdentity D (v 1 / v 3))) := by
    have := congrArg w key
    rw [map_mul, hMapDivIdentity_3, mul_one] at this
    rw [this]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
    rw [map_mul, hMapDivIdentity_13, one_mul]
  refine le_trans (pow_le_pow_left₀ zero_le hT 7) ?_
  rcases le_total (w ((v 0 + v 1) / v 3)) (w (subringIdentity D (v 0 / v 1) / subringIdentity D (v 1 / v 3))) with h | h
  · rw [max_eq_right h]; exact hA
  · rw [max_eq_left h]; exact hE

theorem powLeMax_27 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (u : Fin 4 → F) (Θ : Γ)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (hNeInProof : ∀ i, u i ≠ 0) (hΘ : Θ ≠ 0) (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0)
    (hTBound_3 : Θ ≤ S.finsuppStrictBound 2) (hc : S.finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation S.finsuppStrictBound u)
    (hd : S.w d (u 0 + u 1) < maxCoordinateValuation (S.w d) u) (hlam : lam D (sumIdentityUnfoldEq (S.w d) u) ≠ 0)
    (expInProof_149 : SubDegLowFlagData D (S.w d) (S.δ d) (sumIdentityUnfoldEq (S.w d) u) Θ)
    (hH2 : SubDegLowFlagData D (S.w d) (S.δ d) (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)) Θ)
    (h3 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u 3) = maxCoordinateValuation S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u)) :
    S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u 0 / sumIdentityUnfoldEq S.finsuppStrictBound u 1 * tA D (sumIdentityUnfoldEq S.finsuppStrictBound u) ^ 7) ≤
      max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4 / S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u 1 / sumIdentityUnfoldEq S.finsuppStrictBound u 3) ^ 3) (Θ ^ 7) := by
  have h2 : S.finsuppStrictBound 2 < 1 := S.small
  have hMulMemAdjoin : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hAddEqValuation_8 : S.finsuppStrictBound (u 2 + u 3) < maxCoordinateValuation S.finsuppStrictBound u := by rw [hMulMemAdjoin, Valuation.map_neg]; exact hc
  have hAddEqValuation_7 : S.w d (u 2 + u 3) < maxCoordinateValuation (S.w d) u := by rw [hMulMemAdjoin, Valuation.map_neg]; exact hd
  rw [unfoldEquivEq_4] at h3
  have hn3 : ¬ S.finsuppStrictBound (u 3) < S.finsuppStrictBound (u 2) := by
    intro hlt
    have hs : sumIdentityUnfoldEq S.finsuppStrictBound u 3 = u 2 := by
      unfold sumIdentityUnfoldEq
      rw [if_pos hlt]
      split_ifs <;> simp [swap_apply_def]
    rw [hs] at h3
    have e : S.finsuppStrictBound (u 2 + u 3) = S.finsuppStrictBound (u 2) := Valuation.map_add_eq_of_lt_left _ hlt
    rw [e, h3] at hAddEqValuation_8
    exact lt_irrefl _ hAddEqValuation_8
  have hSymbol_46 : sumIdentityUnfoldEq S.finsuppStrictBound u 3 = u 3 := by
    unfold sumIdentityUnfoldEq
    rw [if_neg hn3]
    split_ifs <;> simp [swap_apply_def]
  rw [hSymbol_46] at h3
  have hPowEqPowLePowRight_36 : S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) :=
    valuationMapAddEqOfLtRightEq_2 _ (by rw [add_comm, h3]; exact hAddEqValuation_8)
  have hnz : ∀ (w : Valuation F Γ) i, w (u i) ≠ 0 := fun w i => (Valuation.ne_zero_iff _).2 (hNeInProof i)
  by_cases hD3EqAdd : S.w d (u 3) = maxCoordinateValuation (S.w d) u
  · have hLeTransIdentity_57 : S.w d (u 2) = S.w d (u 3) :=
      valuationMapAddEqOfLtRightEq_2 _ (by rw [add_comm, hD3EqAdd]; exact hAddEqValuation_7)
    have hLtIrreflIdentity_2 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [hLeTransIdentity_57]; exact lt_irrefl _
    rcases lt_trichotomy (S.finsuppStrictBound (u 0)) (S.finsuppStrictBound (u 1)) with h01Impl | h01Impl | h01Impl
    · have hn : ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := not_lt.2 h01Impl.le
      have hnd : ¬ S.w d (u 1) < S.w d (u 0) := not_lt.2 (absurdNotLtLt S d h01Impl).le
      have hsA : sumIdentityUnfoldEq S.finsuppStrictBound u = u := by unfold sumIdentityUnfoldEq; rw [if_neg hn, if_neg hn3]; rfl
      have hsB : sumIdentityUnfoldEq (S.w d) u = u := by unfold sumIdentityUnfoldEq; rw [if_neg hnd, if_neg hLtIrreflIdentity_2]; rfl
      rw [hsB] at expInProof_149
      rw [hsA]
      exact (maxBound_136 S d u Θ hPrimrecSuccEqZero_11 expInProof_149 hD3EqAdd).2.2
    · have hn : ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := by rw [h01Impl]; exact lt_irrefl _
      have hsA : sumIdentityUnfoldEq S.finsuppStrictBound u = u := by unfold sumIdentityUnfoldEq; rw [if_neg hn, if_neg hn3]; rfl
      rw [hsA]
      by_cases hb : S.w d (u 1) < S.w d (u 0)
      · have hsB : sumIdentityUnfoldEq (S.w d) u = u ∘ swap 0 1 :=     by unfold sumIdentityUnfoldEq; rw [if_pos hb, if_neg hLtIrreflIdentity_2]; rfl
        rw [hsB] at expInProof_149 hlam
        have coeffInProof_53 : S.w d ((u ∘ swap 0 1) 3) = maxCoordinateValuation  (S.w d) (u ∘ swap 0 1) := by
          rw [unfoldLeAntisymmEq_44]
          simpa [swap_apply_def] using hD3EqAdd
        obtain ⟨c1, -, c3Impl⟩ := maxBound_136                 S d _ Θ hPrimrecSuccEqZero_11 expInProof_149 coeffInProof_53
        have hX : S.finsuppStrictBound ((u ∘ swap 0 1) 1 / (u ∘ swap  0   1) 3) = S.finsuppStrictBound (u 1 / u 3) := by
          simp only [Function.comp_apply, swap_apply_right,    map_div₀, h01Impl]
          rw [show swap (0 : Fin 4) 1 3 = 3 by decide]
        rw [hX] at c1 c3Impl
        exact powLeM_8 D S.finsuppStrictBound u (u ∘                   swap 0 1) (by simp) (by simp)
          (by simp [swap_apply_def]) hNeInProof h01Impl hlam (maxLtOne hΘ hTBound_3 h2 c1) c3Impl
      · have hsB : sumIdentityUnfoldEq (S.w d) u = u := by unfold      sumIdentityUnfoldEq; rw [if_neg hb, if_neg hLtIrreflIdentity_2]; rfl
        rw [hsB] at expInProof_149
        exact (maxBound_136 S d u Θ hPrimrecSuccEqZero_11          expInProof_149             hD3EqAdd).2.2
    · have symbolInProof_5 : S.w d (u 1) < S.w d (u 0) := absurdNotLtLt S d h01Impl
      have hsA : sumIdentityUnfoldEq S.finsuppStrictBound u = u ∘ swap 0 1 := by unfold sumIdentityUnfoldEq; rw [if_pos h01Impl, if_neg hn3]; rfl
      have hsB : sumIdentityUnfoldEq (S.w d) u = u ∘ swap 0 1 := by unfold sumIdentityUnfoldEq; rw [if_pos symbolInProof_5, if_neg hLtIrreflIdentity_2]; rfl
      rw [hsB] at expInProof_149
      rw [hsA]
      have coeffInProof_53 : S.w d ((u ∘ swap 0 1) 3) = maxCoordinateValuation (S.w d) (u ∘ swap 0 1) := by
        rw [unfoldLeAntisymmEq_44]
        simpa [swap_apply_def] using hD3EqAdd
      exact (maxBound_136 S d _ Θ hPrimrecSuccEqZero_11 expInProof_149 coeffInProof_53).2.2
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    have hi' : S.w d (u i) = maxCoordinateValuation (S.w d) u := hi.symm
    have hLeTransIdentity_44 : S.w d (u 0) = maxCoordinateValuation (S.w d) u ∧ S.w d (u 1) = maxCoordinateValuation (S.w d) u := by
      fin_cases i
      · have h1 := valuationMapAddEqOfLtRightEq_2 (S.w d) (a := u 0) (b := u 1)
          (by simp only [Fin.zero_eta] at hi'; rw [hi']; exact hd)
        simp only [Fin.zero_eta] at hi'
        exact ⟨hi', h1.trans hi'⟩
      · have h1 := valuationMapAddEqOfLtRightEq_2 (S.w d) (a := u 1) (b := u 0)
          (by simp only [Fin.mk_one] at hi'; rw [add_comm, hi']; exact hd)
        simp only [Fin.mk_one] at hi'
        exact ⟨h1.trans hi', hi'⟩
      · have h1 := valuationMapAddEqOfLtRightEq_2 (S.w d) (a := u 2) (b := u 3)
          (by rw [show u 2 = u ⟨2, by norm_num⟩ from rfl, hi']; exact hAddEqValuation_7)
        exact absurd (h1.trans hi') hD3EqAdd
      · exact absurd hi' hD3EqAdd
    have hA0Impl : S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u := leAntisymmLeSupEq_2 S d u 0 hLeTransIdentity_44.1
    have hA1 : S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u := leAntisymmLeSupEq_2 S d u 1 hLeTransIdentity_44.2
    have hn : ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := by rw [hA0Impl, hA1]; exact lt_irrefl _
    have hsA : sumIdentityUnfoldEq S.finsuppStrictBound u = u := by unfold sumIdentityUnfoldEq; rw [if_neg hn, if_neg hn3]; rfl
    rw [hsA]
    have hnA : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← h3]; exact hnz _ 3
    have hMapDivIdentity_10 : S.finsuppStrictBound (u 3 / u 1) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have hMapDivIdentity_7 : S.finsuppStrictBound (u 1 / u 3) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have hMapDivIdentity_4 : S.finsuppStrictBound (u 2 / u 1) = 1 := by rw [map_div₀, hPowEqPowLePowRight_36, h3, hA1, div_self hnA]
    have hnd : ¬ S.w d (u 1) < S.w d (u 0) := by rw [hLeTransIdentity_44.1, hLeTransIdentity_44.2]; exact lt_irrefl _
    have key : S.finsuppStrictBound (existsFrameFlat u 0 / existsFrameFlat u 1 * tA D (existsFrameFlat u) ^ 7) ≤
        max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
        S.finsuppStrictBound ((u 2 + u 3) / u 1) ^ 7 ≤ max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
      by_cases hb : S.w d (u 3) < S.w d (u 2)
      · have hsB : sumIdentityUnfoldEq (S.w d) u = u ∘ swap 2 3 := by unfold sumIdentityUnfoldEq; rw [if_neg hnd, if_pos hb]; rfl
        rw [hsB] at hH2 hlam
        have coeffInProof_53 : S.w d (existsFrameFlat (u ∘ swap 2 3) 3) = maxCoordinateValuation (S.w d) (existsFrameFlat (u ∘ swap 2 3)) := by
          rw [maxIdentityMaxCommEq_6, unfoldLeAntisymmEq_44]
          simpa [existsFrameFlat, swap_apply_def] using hLeTransIdentity_44.2
        obtain ⟨c1, c2, c3Impl⟩ := maxBound_136 S d            _ Θ hPrimrecSuccEqZero_11 hH2 coeffInProof_53
        have e0 : existsFrameFlat (u ∘ swap 2 3) 0 = u 3 := by simp [existsFrameFlat, swap_apply_def]
        have e1 : existsFrameFlat (u ∘ swap 2 3) 1 = u 2 := by simp [existsFrameFlat, swap_apply_def]
        have e3Impl : existsFrameFlat (u ∘ swap 2 3) 3 = u 1 := by simp [existsFrameFlat, swap_apply_def]
        rw [e0, e1, e3Impl, hMapDivIdentity_4, one_pow, div_one] at c3Impl
        rw [e0, e1, e3Impl, add_comm] at c2
        refine ⟨?_, c2⟩
        have hl' : lam D (existsFrameFlat (u ∘ swap 2 3)) ≠ 0 :=   by
          rw [lamIdentity_61 D _ (by simpa                        [swap_apply_def] using hNeInProof 1)
            (by simpa [swap_apply_def] using hNeInProof 2)]
          exact neg_ne_zero.2 hlam
        have hM : max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < 1 := by
          have := maxLtOne (X := 1) hΘ hTBound_3              h2 (le_trans hTBound_3 h2.le)
          rwa [one_pow, div_one] at this
        exact powLeM_8 D S.finsuppStrictBound (existsFrameFlat u) (existsFrameFlat     (u ∘ swap 2 3))
          (by simp [existsFrameFlat, swap_apply_def]) (by simp [existsFrameFlat, swap_apply_def])
          (by simp [existsFrameFlat, swap_apply_def]) (fun j =>    by fin_cases j <;> exact hNeInProof _)
          (by simpa [existsFrameFlat] using hPowEqPowLePowRight_36) hl' hM c3Impl
      · have hsB : sumIdentityUnfoldEq (S.w d) u = u := by unfold sumIdentityUnfoldEq; rw [if_neg hnd, if_neg hb]; rfl
        rw [hsB] at hH2
        have coeffInProof_53 : S.w d (existsFrameFlat u 3) = maxCoordinateValuation (S.w d) (existsFrameFlat u) := by
          rw [maxIdentityMaxCommEq_6]
          exact hLeTransIdentity_44.2
        obtain ⟨-, c2, c3Impl⟩ := maxBound_136      S d _ Θ hPrimrecSuccEqZero_11 hH2 coeffInProof_53
        have e1 : existsFrameFlat u 1 = u 3 := rfl
        have e3Impl : existsFrameFlat u 3 = u 1 := rfl
        have e0 : existsFrameFlat u 0 = u 2 := rfl
        rw [e1, e3Impl, hMapDivIdentity_10, one_pow, div_one] at c3Impl
        rw [e0, e1, e3Impl] at c2
        exact ⟨c3Impl, c2⟩
    have hvImpl := powLeM_17 D S.finsuppStrictBound (existsFrameFlat u)
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact hNeInProof _)
      (show S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 1) by rw [hPowEqPowLePowRight_36, h3, hA1])
      (show S.finsuppStrictBound (u 3) = S.finsuppStrictBound (u 1) by rw [h3, hA1])
      (show S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) by rw [hA0Impl, hA1]) key.1 key.2
    rw [xIdentity_155] at hvImpl
    rw [hMapDivIdentity_7, one_pow, div_one]
    exact hvImpl

theorem oneEqMax : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [sumIdentityUnfoldEq (C.S y).finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)], (C.S y).finsuppStrictBound (b 3) = maxCoordinateValuation (C.S y).finsuppStrictBound b →
        (C.S y).finsuppStrictBound (b 0 / b 1 * tA D b ^ 7) ≤ max ((C.S y).finsuppStrictBound 2 ^ 7 * Θ ^ 4 / (C.S y).finsuppStrictBound (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hE := oneLtArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  obtain ⟨hDifferentiableOnStrictBound, hdd, expInProof_149, hH2⟩ := h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := arithmeticLevelSeven_35.eq
    rwa [Fin.sum_univ_four] at this
  have hNeInProof := arithmeticLevelSeven_35.ne
  have hlam : lam D (sumIdentityUnfoldEq ((C.S y).w d) u) ≠ 0 := fun h => hL (by rw [← hDifferentiableOnStrictBound, h, Valuation.map_zero])
  intro b hb h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact powLeMax_27 (C.S y) d u Θ hsum hNeInProof hΘ hPrimrecSuccEqZero_11 h2 hE.1 hdd hlam expInProof_149 hH2 h3
  · have hMulMemAdjoin : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have hm := powLeMax_27 (C.S y) d                   (existsFrameFlat u) Θ
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact hNeInProof _) hΘ hPrimrecSuccEqZero_11 h2
      (by
        show (C.S y).finsuppStrictBound (u 2 + u 3) < _
        rw [hMulMemAdjoin, Valuation.map_neg, maxIdentityMaxCommEq_6]
        exact hE.1)
      (by
        show (C.S y).w d (u 2 + u 3) < _
        rw [hMulMemAdjoin, Valuation.map_neg, maxIdentityMaxCommEq_6]
        exact hdd)
      (by
        rw [finCasesSwapApplyDefEq, lamIdentity_61                       D _
          (valueNeZero_345 _ u hNeInProof 1) (valueNeZero_345         _ u hNeInProof 3)]
        exact neg_ne_zero.2 hlam)
      (by rw [finCasesSwapApplyDefEq]; exact                      hH2)
      (by rw [finCasesSwapApplyDefEq, xIdentity_155];                   exact expInProof_149)
      (by rw [finCasesSwapApplyDefEq]; exact                      h3)
    rw [finCasesSwapApplyDefEq] at hm
    exact hm

theorem valueEqZero_1444 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h1 zero_le')
  linear_combination -h2

theorem oneMulMapOneLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  simp only [one_mul, map_one, mul_one] at h1
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg, Nat.cast_ofNat] at h1

theorem addBound_564 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsHomogeneousSubalgebraCondition 2 w δ) {x y z : F} (hs : x + y + z + 1 = 0) (hx : w x ≤ 1) (hy : w y ≤ 1)
    (hz : w z ≤ 1) : w (δ x + δ y + δ z) ≤ w 2 := by
  have h2 : ∀ a b : F, w a ≤ 1 → w b ≤ 1 → w (δ (a + b) - δ a - δ b) ≤ w 2 := fun a b ha hb => by
    have := h.add a b
    rw [Nat.cast_ofNat] at this
    exact this.trans (mul_le_of_le_one_right' (max_le ha hb))
  have hxy : w (x + y) ≤ 1 := (w.map_add x y).trans (max_le hx hy)
  have hxyz : w (x + y + z) ≤ 1 := (w.map_add _ z).trans (max_le hxy hz)
  have e1 := h2 _ _ hxyz (le_of_eq (map_one w))
  have e2 := h2 _ _ hxy hz
  have e3Impl := h2 _ _ hx hy
  have e4 := oneMulMapOneLe h
  rw [hs, valueEqZero_1444 h] at e1
  have key : δ x + δ y + δ z = -(0 - δ (x + y + z) - δ 1) - (δ (x + y + z) - δ (x + y) - δ z) -
      (δ (x + y) - δ x - δ y) - δ 1 := by ring
  rw [key]
  refine w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ e2) e3Impl) e4
  rw [Valuation.map_neg]; exact e1

theorem subringIdentityIdentity_105 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem symbolLeSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) {g1 g2 k : F}
    (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) ≤ w 2 * w (subringIdentity D k) := by
  have e : symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k =
      (δ (g1 * g2) - g1 * δ g2 - g2 * δ g1) / (g1 * g2) * subringIdentity D k := by
    unfold symbol subringIdentity
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_mul' ?_ le_rfl
  have hm := h.mul g1 g2
  rw [Nat.cast_ofNat] at hm
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero h1 h2)), map_mul]
  exact hm

theorem symbolLeSubringIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (k : F) :
    w (symbol D δ 1 k) ≤ w 2 * w (subringIdentity D k) := by
  have e : symbol D δ 1 k = δ 1 * subringIdentity D k := by
    unfold symbol subringIdentity
    rw [Derivation.map_one_eq_zero]
    ring
  rw [e, map_mul]
  exact mul_le_mul' (oneMulMapOneLe h) le_rfl

theorem symbolIdentity_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : symbol D δ g k = -symbol D δ k g := by
  unfold symbol
  rw [mul_comm k g]
  ring

theorem symbolEqZero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : symbol D δ g g = 0 := by
  unfold symbol
  ring

theorem subLeMax_42 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (hw2Impl : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    w (jjImpl D δ' g k - jjImpl D δ g k) ≤ max (w (subringIdentity D g)) (w (subringIdentity D k)) := by
  have h2 : (2 : F) ≠ 0 := fun h => hw2Impl (by rw [h, map_zero])
  have e : jjImpl D δ' g k - jjImpl D δ g k = ((δ' g - δ g - φ * D g) / g * subringIdentity D k -
      (δ' k - δ k - φ * D k) / k * subringIdentity D g) / 2 := by
    unfold jjImpl symbol subringIdentity; field_simp; ring
  have hq : ∀ x, x ≠ 0 → w ((δ' x - δ x - φ * D x) / x) ≤ w 2 := fun x hx => by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]; exact hc x
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl)]
  apply w.map_sub_le
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_left _ _) (hq k hk)

theorem mvPolynomialLeMax_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (hw2Impl : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0) :
    w (mvPolynomialInProof_56 D δ' v - mvPolynomialInProof_56 D δ v) ≤ max 1 (w (tA D v)) := by
  unfold mvPolynomialInProof_56 tA lam
  by_cases hl : subringIdentity D (v 1 / v 3) = 0
  · simp [hl]
  have hp : 0 < w (subringIdentity D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  rw [← sub_div, map_div₀, map_div₀, div_le_iff₀ hp]
  refine (subLeMax_42 D φ hw2Impl hc (div_ne_zero (hvImpl 0) (hvImpl 1))
    (div_ne_zero (hvImpl 1) (hvImpl 3))).trans (max_le ?_ ?_)
  · calc w (subringIdentity D (v 0 / v 1)) = w (subringIdentity D (v 0 / v 1)) / w (subringIdentity D (v 1 / v 3)) *
          w (subringIdentity D (v 1 / v 3)) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc w (subringIdentity D (v 1 / v 3)) = 1 * w (subringIdentity D (v 1 / v 3)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl

theorem mvPolynomialLeMax_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    (v v' : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0) (h3 : v' 3 = v 3)
    (ht : w (tA D v) < 1) : w (mvPolynomialInProof_56 D δ v) ≤ max 1 (w (mvPolynomialInProof_56 D δ v')) := by
  have h2 : (2 : F) ≠ 0 := fun h => hw2Impl (by rw [h, map_zero])
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (hvImpl 0) (hvImpl 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (hvImpl 1) (hvImpl 3)
  have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
  have algebraMapIdentity_6 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
    rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (hvImpl 1)]
  unfold mvPolynomialInProof_56 lam at ⊢
  unfold tA lam at ht
  rw [eg, algebraMapIdentity_6]
  generalize v 0 / v 1 = g at hg ht ⊢
  generalize v 1 / v 3 = k at hk ht ⊢
  by_cases hl : subringIdentity D k = 0
  · simp [hl]
  have hp : 0 < w (subringIdentity D k) := (Valuation.pos_iff w).2 hl
  have hgk := subringIdentityIdentity_105 D hg hk
  have eqnCutSubIff : w (subringIdentity D g) < w (subringIdentity D k) := by
    rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have hSubringIdentityIdentity_45 : w (subringIdentity D (g * k)) = w (subringIdentity D k) := by
    rw [hgk]; exact w.map_add_eq_of_lt_right eqnCutSubIff
  have hSubringIdentityDistinct_2 : subringIdentity D (g * k) ≠ 0 := by
    intro e; rw [e, map_zero] at hSubringIdentityIdentity_45; exact hl ((Valuation.zero_iff w).1 hSubringIdentityIdentity_45.symm)
  have A1 := symbolLeSubringIdentity D h (inv_ne_zero hg) hg (mul_ne_zero hg hk)
  have A2 := symbolLeSubringIdentity_2 D h (g * k)
  have BallEncardCondition := symbolLeSubringIdentity D h hg hk hg
  rw [inv_mul_cancel₀ hg] at A1
  rw [symbolEqZero, symbolIdentity_14 D δ k g] at BallEncardCondition
  have cardInProof_2 : jjImpl D δ g k + jjImpl D δ g⁻¹ (g * k) = (symbol D δ 1 (g * k) -
      (symbol D δ 1 (g * k) - symbol D δ g⁻¹ (g * k) - symbol D δ g (g * k)) +
      (symbol D δ (g * k) g - 0 - -symbol D δ g k)) / 2 := by
    unfold jjImpl
    rw [symbolIdentity_14 D δ g (g * k)]
    ring
  have hE : w (jjImpl D δ g k + jjImpl D δ g⁻¹ (g * k)) ≤ w (subringIdentity D k) := by
    rw [cardInProof_2, map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl)]
    refine le_trans ?_ (le_of_eq (mul_comm (w 2) _))
    have hb : w 2 * w (subringIdentity D (g * k)) ≤ w 2 * w (subringIdentity D k) := by rw [hSubringIdentityIdentity_45]
    have hc : w 2 * w (subringIdentity D g) ≤ w 2 * w (subringIdentity D k) := mul_le_mul' le_rfl eqnCutSubIff.le
    exact w.map_add_le (w.map_sub_le (A2.trans hb) (A1.trans hb)) (BallEncardCondition.trans hc)
  have eq : jjImpl D δ g k / subringIdentity D k = (jjImpl D δ g k + jjImpl D δ g⁻¹ (g * k)) / subringIdentity D k -
      jjImpl D δ g⁻¹ (g * k) / subringIdentity D (g * k) * (subringIdentity D (g * k) / subringIdentity D k) := by
    field_simp; ring
  rw [eq]
  refine (w.map_sub _ _).trans (max_le_max ?_ ?_)
  · rw [map_div₀, div_le_one₀ hp]; exact hE
  · rw [map_mul, map_div₀ w (subringIdentity D (g * k)), hSubringIdentityIdentity_45, div_self hp.ne', mul_one]

theorem mvPolynomialLeMax_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0) (hs : v 0 + v 1 + v 2 + v 3 = 0)
    (he : ∀ i, w (v i) = w (v 3)) (ht : w (tA D v) ≤ 1) :
    w (mvPolynomialInProof_56 D δ v) ≤ max 1 (w (mvPolynomialInProof_56 D δ (existsFrameFlat v))) ∧
      w (mvPolynomialInProof_56 D δ (existsFrameFlat v)) ≤ max 1 (w (mvPolynomialInProof_56 D δ v)) := by
  have h2 : (2 : F) ≠ 0 := fun h => hw2Impl (by rw [h, map_zero])
  have singleIdentity : mvPolynomialInProof_56 D δ (existsFrameFlat v) = jjImpl D δ (v 2 / v 3) (v 3 / v 1) / subringIdentity D (v 3 / v 1) := rfl
  have e1 : v 3 / v 1 = (v 1 / v 3)⁻¹ := (inv_div _ _).symm
  have e0 : v 0 / v 1 = v 0 / v 3 * (v 1 / v 3)⁻¹ := by
    rw [inv_div, div_mul_div_comm, mul_comm (v 3) (v 1), mul_div_mul_right _ _ (hvImpl 3)]
  have hs' : v 0 / v 3 + v 1 / v 3 + v 2 / v 3 + 1 = 0 := by
    field_simp [hvImpl 3]; linear_combination hs
  have hw : ∀ i, w (v i / v 3) = 1 := fun i => by
    rw [map_div₀, he i, div_self ((Valuation.ne_zero_iff w).2 (hvImpl 3))]
  have hx0 : v 0 / v 3 ≠ 0 := div_ne_zero (hvImpl 0) (hvImpl 3)
  have hy0 : v 1 / v 3 ≠ 0 := div_ne_zero (hvImpl 1) (hvImpl 3)
  have hz0Impl : v 2 / v 3 ≠ 0 := div_ne_zero (hvImpl 2) (hvImpl 3)
  have hx1 := hw 0
  have hy1 := hw 1
  have hz1Impl := hw 2
  unfold tA lam at ht
  rw [singleIdentity]
  unfold mvPolynomialInProof_56 lam
  rw [e1, e0]
  rw [e0] at ht
  generalize v 0 / v 3 = x at hx0 hx1 hs' ht ⊢
  generalize v 1 / v 3 = y at hy0 hy1 hs' ht ⊢
  generalize v 2 / v 3 = z at hz0Impl hz1Impl hs' ht ⊢
  have hoi : subringIdentity D y⁻¹ = -subringIdentity D y := by
    have := subringIdentityIdentity_105 D hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0] at this
    have h1 : subringIdentity D 1 = 0 := by unfold subringIdentity; rw [Derivation.map_one_eq_zero, zero_div]
    linear_combination -this + h1
  rw [hoi]
  by_cases hl : subringIdentity D y = 0
  · simp [hl]
  have hp : 0 < w (subringIdentity D y) := (Valuation.pos_iff w).2 hl
  have hD : D x + D y + D z = 0 := by
    have := congrArg D hs'
    rw [map_add, map_add, map_add, Derivation.map_one_eq_zero, map_zero] at this
    linear_combination this
  have hxy := subringIdentityIdentity_105 D (mul_ne_zero hx0 (inv_ne_zero hy0)) hy0
  rw [inv_mul_cancel_right₀ hy0] at hxy
  have hwx : w (subringIdentity D x) ≤ w (subringIdentity D y) := by
    rw [hxy]
    refine w.map_add_le ?_ le_rfl
    rw [map_div₀, div_le_one₀ hp] at ht
    exact ht
  have hwz : w (subringIdentity D z) ≤ w (subringIdentity D y) := by
    have ez : subringIdentity D z = -(x * subringIdentity D x + y * subringIdentity D y) / z := by
      unfold subringIdentity; field_simp; linear_combination hD
    rw [ez, map_div₀, hz1Impl, div_one, Valuation.map_neg]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hx1, one_mul]; exact hwx
    · rw [map_mul, hy1, one_mul]
  have B1Impl := symbolLeSubringIdentity D h hx0 (inv_ne_zero hy0) hy0
  have B2Impl := symbolLeSubringIdentity D h hy0 (inv_ne_zero hy0) hy0
  have MatrixDetCondition := symbolLeSubringIdentity D h hy0 (inv_ne_zero hy0) hz0Impl
  rw [mul_inv_cancel₀ hy0, symbolEqZero] at B2Impl
  rw [mul_inv_cancel₀ hy0] at MatrixDetCondition
  have S1 := symbolLeSubringIdentity_2 D h y
  have S2Impl := symbolLeSubringIdentity_2 D h z
  have MvPowerSeriesMonomialCondition : x * symbol D δ x y + z * symbol D δ z y = (δ x + δ y + δ z) * subringIdentity D y := by
    have hDx : D x = -D y - D z := by linear_combination hD
    unfold symbol subringIdentity
    rw [hDx]
    field_simp
    ring
  have frameInProof_8 : w ((δ x + δ y + δ z) * subringIdentity D y) ≤ w 2 * w (subringIdentity D y) := by
    rw [map_mul]
    exact mul_le_mul' (addBound_564 h hs' hx1.le hy1.le hz1Impl.le) le_rfl
  have eRImpl : x * (jjImpl D δ (x * y⁻¹) y / subringIdentity D y) + z * (jjImpl D δ z y⁻¹ / -subringIdentity D y) =
      ((δ x + δ y + δ z) * subringIdentity D y + x * (symbol D δ (x * y⁻¹) y - symbol D δ x y -
        symbol D δ y⁻¹ y) + x * symbol D δ 1 y - x * (symbol D δ 1 y - 0 - symbol D δ y⁻¹ y) +
        z * symbol D δ 1 z - z * (symbol D δ 1 z - symbol D δ y z - symbol D δ y⁻¹ z)) /
        (2 * subringIdentity D y) := by
    rw [← MvPowerSeriesMonomialCondition]
    unfold jjImpl
    rw [symbolIdentity_14 D δ z y⁻¹, symbolIdentity_14 D δ y z]
    field_simp
    ring
  have hR : w (x * (jjImpl D δ (x * y⁻¹) y / subringIdentity D y) + z * (jjImpl D δ z y⁻¹ / -subringIdentity D y)) ≤ 1 := by
    rw [eRImpl, map_div₀, div_le_one₀ (by rw [map_mul]; exact mul_pos (zero_lt_iff.2 hw2Impl) hp),
      map_mul]
    have hb : w 2 * w (subringIdentity D z) ≤ w 2 * w (subringIdentity D y) := mul_le_mul' le_rfl hwz
    have hxm : ∀ t, w t ≤ w 2 * w (subringIdentity D y) → w (x * t) ≤ w 2 * w (subringIdentity D y) := fun t ht' => by
      rw [map_mul, hx1, one_mul]; exact ht'
    have hzmImpl : ∀ t, w t ≤ w 2 * w (subringIdentity D y) → w (z * t) ≤ w 2 * w (subringIdentity D y) := fun t ht' => by
      rw [map_mul, hz1Impl, one_mul]; exact ht'
    refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le frameInProof_8
      (hxm _ B1Impl)) (hxm _ S1)) (hxm _ B2Impl)) (hzmImpl _ (S2Impl.trans hb))) (hzmImpl _ (MatrixDetCondition.trans hb))
  constructor
  · have ex : jjImpl D δ (x * y⁻¹) y / subringIdentity D y = x⁻¹ * ((x * (jjImpl D δ (x * y⁻¹) y / subringIdentity D y) +
        z * (jjImpl D δ z y⁻¹ / -subringIdentity D y)) - z * (jjImpl D δ z y⁻¹ / -subringIdentity D y)) := by
      field_simp; ring
    rw [ex, map_mul, map_inv₀, hx1, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hz1Impl, one_mul]
  · have ez : jjImpl D δ z y⁻¹ / -subringIdentity D y = z⁻¹ * ((x * (jjImpl D δ (x * y⁻¹) y / subringIdentity D y) +
        z * (jjImpl D δ z y⁻¹ / -subringIdentity D y)) - x * (jjImpl D δ (x * y⁻¹) y / subringIdentity D y)) := by
      field_simp; ring
    rw [ez, map_mul, map_inv₀, hz1Impl, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hx1, one_mul]

theorem subringIdentityIdentity_165 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  have := subringIdentityIdentity_105 D hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at this
  have h1 : subringIdentity D 1 = 0 := by unfold subringIdentity; rw [Derivation.map_one_eq_zero, zero_div]
  linear_combination -this + h1

theorem mvPolynomialLeOne_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (hw2Impl : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0)
    (ht : w (tA D v) ≤ 1) (hd : w (mvPolynomialInProof_56 D δ' v) ≤ 1) : w (mvPolynomialInProof_56 D δ v) ≤ 1 := by
  have h1 := mvPolynomialLeMax_9 D φ hw2Impl hc v hvImpl
  rw [max_eq_left ht] at h1
  have e : mvPolynomialInProof_56 D δ v = mvPolynomialInProof_56 D δ' v - (mvPolynomialInProof_56 D δ' v - mvPolynomialInProof_56 D δ v) := by ring
  rw [e]
  exact w.map_sub_le hd h1

theorem mvPolynomialLeOne_39 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (φ : F)
    (hw2Impl : w 2 ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v v' : Fin 4 → F)
    (hvImpl : ∀ i, v i ≠ 0) (hv' : ∀ i, v' i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0)
    (h3 : v' 3 = v 3) (ht : w (tA D v) < 1) (hd : w (mvPolynomialInProof_56 D δ' v') ≤ 1) : w (mvPolynomialInProof_56 D δ v) ≤ 1 := by
  by_cases hl : subringIdentity D (v 1 / v 3) = 0
  · unfold mvPolynomialInProof_56 lam; rw [hl, div_zero, map_zero]; exact zero_le'
  have hp : 0 < w (subringIdentity D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (hvImpl 0) (hvImpl 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (hvImpl 1) (hvImpl 3)
  have eqnCutSubIff : w (subringIdentity D (v 0 / v 1)) < w (subringIdentity D (v 1 / v 3)) := by
    unfold tA lam at ht; rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have ht' : w (tA D v') ≤ 1 := by
    have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
    have algebraMapIdentity_6 : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
      rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (hvImpl 1)]
    unfold tA lam
    rw [eg, algebraMapIdentity_6, subringIdentityIdentity_165 D hg, subringIdentityIdentity_105 D hg hk, map_div₀,
      Valuation.map_neg, w.map_add_eq_of_lt_right eqnCutSubIff]
    exact (div_le_one₀ hp).2 eqnCutSubIff.le
  have hj' := mvPolynomialLeOne_68 D φ hw2Impl hc v' hv' ht' hd
  exact (mvPolynomialLeMax_3 D h hw2Impl v v' hvImpl h0 h1 h3 ht).trans (max_le le_rfl hj')

theorem powLeC_2 {a j jd t c : Γ} (hj : j ≤ max jd (max 1 t))
    (hA : a ^ 2 * jd ^ 14 ≤ c) (hT : a ^ 2 * t ^ 14 ≤ c) (ha : a ^ 2 ≤ c) :
    a ^ 2 * j ^ 14 ≤ c := by
  rcases le_max_iff.1 hj with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hA
  · rcases le_max_iff.1 h with h | h
    · exact (mul_le_mul' le_rfl (pow_le_one' h 14)).trans (by rw [mul_one]; exact ha)
    · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hT

theorem powLeTwo_2 {X s Θ two : Γ} (hX : X ≤ max (two ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7))
    (h1 : Θ ≤ s) (h2 : Θ ≤ two) (h0 : Θ ≠ 0) (h21 : two < 1) : X ^ 2 ≤ two ^ 7 := by
  have hOneStrictBound_2 : Θ ≤ 1 := h2.trans h21.le
  have hs : 0 < s := lt_of_lt_of_le (zero_lt_iff.2 h0) h1
  have hA : two ^ 7 * Θ ^ 4 / s ^ 3 ≤ two ^ 7 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hs.ne'))]
    refine mul_le_mul' le_rfl ?_
    calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
      _ ≤ s ^ 3 * 1 := mul_le_mul' (pow_le_pow_left' h1 3) hOneStrictBound_2
      _ = s ^ 3 := mul_one _
  have hX' : X ≤ two ^ 7 := hX.trans (max_le hA (pow_le_pow_left' h2 7))
  have hTwoEqPowLeOne : two ^ 7 ≤ 1 := pow_le_one' h21.le 7
  calc X ^ 2 = X * X := sq X
    _ ≤ two ^ 7 * 1 := mul_le_mul' hX' (hX'.trans hTwoEqPowLeOne)
    _ = two ^ 7 := mul_one _

theorem mvPolynomialLeMax_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (h : S.w d ((v 0 / v 1) ^ 2 * mvPolynomialInProof_56 D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.finsuppStrictBound ((v 0 / v 1) ^ 2 * mvPolynomialInProof_56 D δ v ^ 14) ≤ max (S.finsuppStrictBound 2 ^ 7) (S.finsuppStrictBound (v 0 / v 1) ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · rw [← map_pow] at h
    exact le_max_of_le_left (by rw [← map_pow]; exact valuationMapZeroLe S d h)
  · rw [← map_pow] at h
    exact le_max_of_le_right (by rw [← map_pow]; exact valuationMapZeroLe S d h)

theorem mvPolynomialLeOne_46 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (hv1 : v 1 ≠ 0) (he : S.finsuppStrictBound (v 0) = S.finsuppStrictBound (v 1)) (h21 : S.finsuppStrictBound 2 < 1)
    (h : S.w d ((v 0 / v 1) ^ 2 * mvPolynomialInProof_56 D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.finsuppStrictBound (mvPolynomialInProof_56 D δ v) ≤ 1 := by
  have h' := mvPolynomialLeMax_6 S d δ v h
  have e1 : S.finsuppStrictBound (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, map_pow, e1, one_pow, one_mul,
    max_eq_right (pow_le_one' h21.le 7)] at h'
  by_contra hc
  exact absurd h' (not_le.2 (one_lt_pow' (not_le.1 hc) (by norm_num)))

theorem oneStrictBound_130 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} (v : Fin 4 → F) {Θ : Γ} (hv1 : v 1 ≠ 0)
    (he : w (v 0) = w (v 1)) (h21 : w 2 < 1) (h1 : Θ ≤ w (v 1 / v 3)) (h2 : Θ ≤ w 2)
    (h0 : Θ ≠ 0) (hG : w (v 0 / v 1 * tA D v ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (v 1 / v 3) ^ 3) (Θ ^ 7)) : w (tA D v) < 1 := by
  have h := powLeTwo_2 hG h1 h2 h0 h21
  have e1 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, e1, one_mul, ← pow_mul] at h
  by_contra hc
  have h7 : (1 : Γ) ≤ w 2 ^ 7 := by
    calc (1 : Γ) = 1 ^ (7 * 2) := (one_pow _).symm
      _ ≤ w (tA D v) ^ (7 * 2) := pow_le_pow_left' (not_lt.1 hc) _
      _ ≤ _ := h
  exact absurd h7 (not_le.2 (pow_lt_one' h21 (by norm_num)))

theorem mvPolynomialLeMax_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0)
    {Θ : Γ} (hw2Impl : S.finsuppStrictBound 2 ≠ 0) (h21 : S.finsuppStrictBound 2 < 1) (h1 : Θ ≤ S.finsuppStrictBound (v 1 / v 3))
    (h2 : Θ ≤ S.finsuppStrictBound 2) (h0 : Θ ≠ 0)
    (hG : S.finsuppStrictBound (v 0 / v 1 * tA D v ^ 7) ≤
      max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4 / S.finsuppStrictBound (v 1 / v 3) ^ 3) (Θ ^ 7))
    (hd : S.w d ((v 0 / v 1) ^ 2 * mvPolynomialInProof_56 D (S.δ d) v ^ 14) ≤
      max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.finsuppStrictBound ((v 0 / v 1) ^ 2 * mvPolynomialInProof_56 D S.δ0 v ^ 14) ≤ max (S.finsuppStrictBound 2 ^ 7) (S.finsuppStrictBound (v 0 / v 1) ^ 2) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hA := mvPolynomialLeMax_6 S d (S.δ d) v hd
  have hT := powLeTwo_2 hG h1 h2 h0 h21
  have hj := mvPolynomialLeMax_9 D φ hw2Impl hc v hvImpl
  have hj' : S.finsuppStrictBound (mvPolynomialInProof_56 D S.δ0 v) ≤ max (S.finsuppStrictBound (mvPolynomialInProof_56 D (S.δ d) v)) (max 1 (S.finsuppStrictBound (tA D v))) := by
    have e : mvPolynomialInProof_56 D S.δ0 v = mvPolynomialInProof_56 D (S.δ d) v - (mvPolynomialInProof_56 D (S.δ d) v - mvPolynomialInProof_56 D S.δ0 v) := by ring
    rw [e]
    exact (S.finsuppStrictBound.map_sub _ _).trans (max_le_max le_rfl hj)
  rw [map_mul, map_pow, map_pow] at hA ⊢
  rw [map_mul, map_pow, mul_pow, ← pow_mul, show 7 * 2 = 14 from rfl] at hT
  exact powLeC_2 hj' hA (hT.trans (le_max_left _ _)) (le_max_right _ _)

theorem mvPolynomialLeMax_8 {K F : Type} [Field F] {w : Valuation F Γ} [Field K]
    [Algebra K F] {D : Derivation K F F} {δ : F → F} (v : Fin 4 → F) (h : w (mvPolynomialInProof_56 D δ v) ≤ 1) :
    w ((v 0 / v 1) ^ 2 * mvPolynomialInProof_56 D δ v ^ 14) ≤ max (w 2 ^ 7) (w (v 0 / v 1) ^ 2) := by
  rw [map_mul, map_pow, map_pow]
  exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h 14)).trans_eq (mul_one _))

theorem unfoldLeAntisymmEq_36 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (f : Fin 4 → Fin 4) (hf : Function.Surjective f) : maxCoordinateValuation w (v ∘ f) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i))
    (Finset.mem_univ (f i))) (Finset.sup_le fun i _ => ?_)
  obtain ⟨j, rfl⟩ := hf i
  exact Finset.le_sup (f := fun j => w ((v ∘ f) j)) (Finset.mem_univ j)

theorem finCasesEq_25 {F : Type} (v : Fin 4 → F) :
    existsFrameFlat v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem symbolEq_4 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat v) = maxCoordinateValuation w v := by
  rw [finCasesEq_25]
  exact unfoldLeAntisymmEq_36 w v _ (by decide)

theorem leSupMemUnivLe_15 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (i : Fin 4) : w (v i) ≤ maxCoordinateValuation w v :=
  Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)

theorem ltTrichotomyMapAddEqOfLtLeftEq {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  rcases lt_trichotomy (w b) (w a) with hl | he | hg
  · rw [w.map_add_eq_of_lt_left hl] at h; exact absurd h (lt_irrefl _)
  · exact he
  · rw [w.map_add_eq_of_lt_right hg] at h; exact absurd (h.trans hg) (lt_irrefl _)

theorem absurdNotLtLt_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (valuationMapZeroLe S d (not_lt.1 hc)) (not_le.2 hgh)

theorem uIdentity_36 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h01Impl : ¬ w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : sumIdentityUnfoldEq w u = u := by
  unfold sumIdentityUnfoldEq; rw [if_neg h01Impl, if_neg h23]; rfl

theorem swapIdentity_19 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h01Impl : w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : sumIdentityUnfoldEq w u = u ∘ swap 0 1 := by
  unfold sumIdentityUnfoldEq; rw [if_pos h01Impl, if_neg h23]; rfl

theorem swapIdentity_15 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h01Impl : ¬ w (u 1) < w (u 0)) (h23 : w (u 3) < w (u 2)) : sumIdentityUnfoldEq w u = u ∘ swap 2 3 := by
  unfold sumIdentityUnfoldEq; rw [if_neg h01Impl, if_pos h23]; rfl

theorem unfoldIfNegEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : ¬ w (u 3) < w (u 2)) : sumIdentityUnfoldEq w u 3 = u 3 := by
  unfold sumIdentityUnfoldEq; rw [if_neg h23]; split_ifs <;> rfl

theorem unfoldIfPosEq_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : w (u 3) < w (u 2)) : sumIdentityUnfoldEq w u 3 = u 2 := by
  unfold sumIdentityUnfoldEq; rw [if_pos h23]; split_ifs <;> rfl

theorem unfoldFinCasesEq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w (existsFrameFlat u) = existsFrameFlat (sumIdentityUnfoldEq w u) := by
  have e0 : existsFrameFlat u 0 = u 2 := rfl
  have e1 : existsFrameFlat u 1 = u 3 := rfl
  have e2 : existsFrameFlat u 2 = u 0 := rfl
  have e3Impl : existsFrameFlat u 3 = u 1 := rfl
  unfold sumIdentityUnfoldEq
  rw [e0, e1, e2, e3Impl]
  funext i
  split_ifs <;> fin_cases i <;> rfl

theorem vIdentity_85 {F : Type} (v : Fin 4 → F) : existsFrameFlat (existsFrameFlat v) = v := by
  funext i; fin_cases i <;> rfl

theorem mvPolynomialLeMax_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : u 0 + u 1 + u 2 + u 3 = 0) (hw2Impl : S.finsuppStrictBound 2 ≠ 0) {Θ : Γ} (hΘ : Θ ≠ 0)
    (hTBound_3 : Θ ≤ S.finsuppStrictBound 2) (hc0 : S.finsuppStrictBound (u 2 + u 3) < maxCoordinateValuation S.finsuppStrictBound u)
    (symbolInProof_5 : S.w d (u 0 + u 1) < maxCoordinateValuation (S.w d) u) (symbolInProof_8 : S.w d (u 2 + u 3) < maxCoordinateValuation (S.w d) u)
    (differentiableOnBall_4 : SubDegLowFlagData D (S.w d) (S.δ d) (sumIdentityUnfoldEq (S.w d) u) Θ)
    (symbolInProof_9 : SubDegLowFlagData D (S.w d) (S.δ d) (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)) Θ)
    (hG : ∀ b ∈ [sumIdentityUnfoldEq S.finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)], S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound b →
      S.finsuppStrictBound (b 0 / b 1 * tA D b ^ 7) ≤ max (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4 / S.finsuppStrictBound (b 1 / b 3) ^ 3) (Θ ^ 7))
    (hF : ∀ b ∈ [sumIdentityUnfoldEq S.finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)], S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound b →
      Θ ≤ S.finsuppStrictBound (b 1 / b 3))
    (hfull : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u 3) = maxCoordinateValuation S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u)) :
    S.finsuppStrictBound ((sumIdentityUnfoldEq S.finsuppStrictBound u 0 / sumIdentityUnfoldEq S.finsuppStrictBound u 1) ^ 2 * mvPolynomialInProof_56 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound u) ^ 14) ≤
      max (S.finsuppStrictBound 2 ^ 7) (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u 0 / sumIdentityUnfoldEq S.finsuppStrictBound u 1) ^ 2) := by
  have h21 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  have hCoeffMemSubring := hG _ (by simp) hfull
  have hFc := hF _ (by simp) hfull
  have hPolynomialEqZero_2 := hG (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)) (by simp)
  have hFa := hF (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)) (by simp)
  have hSurjectiveEqSwap : ∀ a b : Fin 4, Function.Surjective (swap a b) := fun a b => (swap a b).surjective
  have hPowBound_129 : ¬ S.finsuppStrictBound (u 3) < S.finsuppStrictBound (u 2) := by
    intro hP
    rw [unfoldIfPosEq_3 _ _ hP, sumIdentityUnfoldEq, unfoldLeAntisymmEq_36 _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at hfull
    rw [S.finsuppStrictBound.map_add_eq_of_lt_left hP, hfull] at hc0
    exact lt_irrefl _ hc0
  have lamInProof_81 : S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := by
    have := hfull
    rw [unfoldIfNegEq_2 _ _ hPowBound_129, sumIdentityUnfoldEq, unfoldLeAntisymmEq_36 _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at this
    exact this
  have h2InProof_4 : S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) := by
    apply ltTrichotomyMapAddEqOfLtLeftEq S.finsuppStrictBound (a := u 3)
    rw [add_comm, lamInProof_81]; exact hc0
  by_cases hfd : S.w d (u 3) = maxCoordinateValuation (S.w d) u
  ·
    have h2InProof_3 : S.w d (u 2) = S.w d (u 3) := by
      apply ltTrichotomyMapAddEqOfLtLeftEq (S.w d) (a := u 3)
      rw [add_comm, hfd]; exact symbolInProof_8
    have hLtIrreflIdentity : ¬ S.w d (u 3) < S.w d (u 2) := by rw [h2InProof_3]; exact lt_irrefl _
    by_cases hIsIntegralEqBy_8 : S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0)
    · have hSymbol_4 := absurdNotLtLt_2 S d hIsIntegralEqBy_8
      rw [swapIdentity_19 _ _ hIsIntegralEqBy_8 hPowBound_129] at hCoeffMemSubring hFc ⊢
      rw [swapIdentity_19 _ _ hSymbol_4 hLtIrreflIdentity] at differentiableOnBall_4
      have hd := (differentiableOnBall_4 (by
        rw [unfoldLeAntisymmEq_36 _ _ _ (hSurjectiveEqSwap 0 1)]; exact hfd)).2.2.2.1
      exact mvPolynomialLeMax_4 S d _ (fun i => hu _) hw2Impl h21 hFc hTBound_3 hΘ hCoeffMemSubring hd
    · rw [uIdentity_36 _ _ hIsIntegralEqBy_8 hPowBound_129] at hCoeffMemSubring hFc ⊢
      by_cases hSymbol_4 : S.w d (u 1) < S.w d (u 0)
      ·
        have he : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := by
          rcases lt_trichotomy (S.finsuppStrictBound (u 0)) (S.finsuppStrictBound (u 1)) with hl | he | hg
          · exact absurd (absurdNotLtLt_2 S d hl) (not_lt.2 hSymbol_4.le)
          · exact he
          · exact absurd hg hIsIntegralEqBy_8
        rw [swapIdentity_19 _ _ hSymbol_4 hLtIrreflIdentity] at differentiableOnBall_4
        have hd := (differentiableOnBall_4 (by
          rw [unfoldLeAntisymmEq_36 _ _ _ (hSurjectiveEqSwap 0 1)]; exact hfd)).2.2.2.1
        have hj := mvPolynomialLeOne_46 S d (S.δ d) (u ∘ swap 0 1) (hu _)
          (show S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 0) from he.symm) h21 hd
        have ht := oneStrictBound_130 u (hu 1) he h21 hFc hTBound_3 hΘ hCoeffMemSubring
        exact mvPolynomialLeMax_8 u (mvPolynomialLeOne_39 D hap φ hw2Impl hc u
          (u ∘ swap 0 1) hu (fun i => hu _) rfl rfl rfl ht hj)
      · rw [uIdentity_36 _ _ hSymbol_4 hLtIrreflIdentity] at differentiableOnBall_4
        have hd := (differentiableOnBall_4 hfd).2.2.2.1
        exact mvPolynomialLeMax_4 S d _ hu hw2Impl h21 hFc hTBound_3 hΘ hCoeffMemSubring hd
  ·
    have hSymbol_12 : S.w d (u 0) = maxCoordinateValuation (S.w d) u ∧ S.w d (u 1) = maxCoordinateValuation (S.w d) u := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d (u i))
      have hi' : maxCoordinateValuation (S.w d) u = S.w d (u i) := hi
      fin_cases i
      · have := ltTrichotomyMapAddEqOfLtLeftEq (S.w d) (a := u 0) (b := u 1)
          (by rw [← show maxCoordinateValuation (S.w d) u = S.w d (u 0) from hi']; exact symbolInProof_5)
        exact ⟨hi'.symm, this.trans hi'.symm⟩
      · have := ltTrichotomyMapAddEqOfLtLeftEq (S.w d) (a := u 1) (b := u 0)
          (by rw [add_comm, ← show maxCoordinateValuation (S.w d) u = S.w d (u 1) from hi']; exact symbolInProof_5)
        exact ⟨this.trans hi'.symm, hi'.symm⟩
      · have := ltTrichotomyMapAddEqOfLtLeftEq (S.w d) (a := u 2) (b := u 3)
          (by rw [← show maxCoordinateValuation (S.w d) u = S.w d (u 2) from hi']; exact symbolInProof_8)
        exact absurd (this.trans hi'.symm) hfd
      · exact absurd hi'.symm hfd
    have hcen : ∀ i, S.finsuppStrictBound (u i) = S.finsuppStrictBound (u 3) := by
      have hValuationEqValuationLeOne : ∀ j, S.finsuppStrictBound (u j) ≤ S.finsuppStrictBound (u 3) := fun j => lamInProof_81 ▸ leSupMemUnivLe_15 _ _ j
      have hgeImpl : ∀ j, S.w d (u j) = maxCoordinateValuation (S.w d) u → S.finsuppStrictBound (u j) = S.finsuppStrictBound (u 3) := fun j hj =>
        le_antisymm (hValuationEqValuationLeOne j) (valuationMapZeroLe S d
          (hj ▸ leSupMemUnivLe_15 (S.w d) u 3))
      intro i; fin_cases i
      · exact hgeImpl 0 hSymbol_12.1
      · exact hgeImpl 1 hSymbol_12.2
      · exact h2InProof_4
      · rfl
    have hIsIntegralEqBy_8 : ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := by
      rw [hcen 0, hcen 1]; exact lt_irrefl _
    have hSymbol_4 : ¬ S.w d (u 1) < S.w d (u 0) := by
      rw [hSymbol_12.1, hSymbol_12.2]; exact lt_irrefl _
    rw [uIdentity_36 _ _ hIsIntegralEqBy_8 hPowBound_129] at hCoeffMemSubring hFc hPolynomialEqZero_2 hFa ⊢
    have hfaImpl : S.finsuppStrictBound (existsFrameFlat u 3) = maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat u) := by
      rw [symbolEq_4, ← lamInProof_81]; exact hcen 1
    have hHaIdentity := hPolynomialEqZero_2 hfaImpl
    have hMonoIdentity_13 := hFa hfaImpl
    have hRpowLeOneOfOneLeOfNonposIdentity : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := (hcen 0).trans (hcen 1).symm
    have addBoundCls := oneStrictBound_130 (existsFrameFlat u) (hu 3) h2InProof_4 h21 hMonoIdentity_13 hTBound_3 hΘ hHaIdentity
    have htu := oneStrictBound_130 u (hu 1) hRpowLeOneOfOneLeOfNonposIdentity h21 hFc hTBound_3 hΘ hCoeffMemSubring
    suffices hjaImpl : S.finsuppStrictBound (mvPolynomialInProof_56 D S.δ0 (existsFrameFlat u)) ≤ 1 by
      refine mvPolynomialLeMax_8 u ?_
      exact ((mvPolynomialLeMax_10 D hap hw2Impl u hu hs hcen htu.le).1).trans (max_le le_rfl hjaImpl)
    by_cases hLtIrreflIdentity : S.w d (u 3) < S.w d (u 2)
    · rw [swapIdentity_15 _ _ hSymbol_4 hLtIrreflIdentity] at symbolInProof_9
      have hd := (symbolInProof_9 (by
        rw [symbolEq_4, unfoldLeAntisymmEq_36 _ _ _ (hSurjectiveEqSwap 2 3)]
        exact hSymbol_12.2)).2.2.2.1
      have hj := mvPolynomialLeOne_46 S d (S.δ d) (existsFrameFlat (u ∘ swap 2 3)) (hu _)
        (show S.finsuppStrictBound (u 3) = S.finsuppStrictBound (u 2) from h2InProof_4.symm) h21 hd
      exact mvPolynomialLeOne_39 D hap φ hw2Impl hc (existsFrameFlat u) (existsFrameFlat (u ∘ swap 2 3))
        (fun i => by
        rw [finCasesEq_25]; exact hu _) (fun i => by
        rw [finCasesEq_25]; exact hu _) rfl rfl rfl addBoundCls hj
    · rw [uIdentity_36 _ _ hSymbol_4 hLtIrreflIdentity] at symbolInProof_9
      have hd := (symbolInProof_9 (by rw [symbolEq_4]; exact hSymbol_12.2)).2.2.2.1
      have hj := mvPolynomialLeOne_46 S d (S.δ d) (existsFrameFlat u) (hu _)
        (show S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) from h2InProof_4) h21 hd
      exact mvPolynomialLeOne_68 D φ hw2Impl hc (existsFrameFlat u) (fun i => by
        rw [finCasesEq_25]; exact hu _) addBoundCls.le hj

theorem oneEqMvPolynomial : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [sumIdentityUnfoldEq (C.S y).finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)], (C.S y).finsuppStrictBound (b 3) = maxCoordinateValuation (C.S y).finsuppStrictBound b →
        (C.S y).finsuppStrictBound ((b 0 / b 1) ^ 2 * mvPolynomialInProof_56 D (C.S y).δ0 b ^ 14) ≤ max ((C.S y).finsuppStrictBound 2 ^ 7) ((C.S y).finsuppStrictBound (b 0 / b 1) ^ 2) := by
  intro subgroupInProof_125 hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1 b hb h3
  have hE := oneLtArithmetic subgroupInProof_125 hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have logHeightInProof_9 := oneEqMax_2 subgroupInProof_125 hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have liftInProof_38 := oneEqMax subgroupInProof_125 hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  obtain ⟨-, symbolInProof_5, expInProof_149, hH2⟩ := h1
  have hu := arithmeticLevelSeven_35.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by have := arithmeticLevelSeven_35.eq; rwa [Fin.sum_univ_four] at this
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hw2Impl : (C.S y).finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 ofMulPow_2
  have epsInProof_12 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hc0 : (C.S y).finsuppStrictBound (u 2 + u 3) < maxCoordinateValuation (C.S y).finsuppStrictBound u := by
    rw [epsInProof_12, Valuation.map_neg]; exact hE.1
  have symbolInProof_8 : (C.S y).w d (u 2 + u 3) < maxCoordinateValuation ((C.S y).w d) u := by
    rw [epsInProof_12, Valuation.map_neg]; exact symbolInProof_5
  have hF' := fun b hb h => (logHeightInProof_9.2 b hb h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact mvPolynomialLeMax_5 (C.S y) d u hu hsum hw2Impl hΘ h2 hc0 symbolInProof_5 symbolInProof_8 expInProof_149 hH2 liftInProof_38 hF' h3
  · have hua : ∀ i, existsFrameFlat u i ≠ 0 := fun i => by rw [finCasesEq_25]; exact hu _
    have hsa : existsFrameFlat u 0 + existsFrameFlat u 1 + existsFrameFlat u 2 + existsFrameFlat u 3 = 0 := by
      show u 2 + u 3 + u 0 + u 1 = 0
      linear_combination hsum
    have hAddEqBy_147 : (C.S y).finsuppStrictBound (existsFrameFlat u 2 + existsFrameFlat u 3) < maxCoordinateValuation (C.S y).finsuppStrictBound (existsFrameFlat u) := by
      rw [symbolEq_4]; exact hE.1
    have hAddEqBy_171 : (C.S y).w d (existsFrameFlat u 0 + existsFrameFlat u 1) < maxCoordinateValuation ((C.S y).w d) (existsFrameFlat u) := by
      rw [symbolEq_4]; exact symbolInProof_8
    have hAddEqBy_128 : (C.S y).w d (existsFrameFlat u 2 + existsFrameFlat u 3) < maxCoordinateValuation ((C.S y).w d) (existsFrameFlat u) := by
      rw [symbolEq_4]; exact symbolInProof_5
    have hmem : ∀ b, b ∈ [sumIdentityUnfoldEq (C.S y).finsuppStrictBound (existsFrameFlat u), existsFrameFlat (sumIdentityUnfoldEq (C.S y).finsuppStrictBound (existsFrameFlat u))] →
        b ∈ [sumIdentityUnfoldEq (C.S y).finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)] := by
      intro b hb
      rw [unfoldFinCasesEq, vIdentity_85] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      exact hb.symm
    have := mvPolynomialLeMax_5 (C.S y) d (existsFrameFlat u) hua hsa hw2Impl hΘ h2 hAddEqBy_147 hAddEqBy_171 hAddEqBy_128
      (by rw [unfoldFinCasesEq]; exact hH2)
      (by rw [unfoldFinCasesEq, vIdentity_85]; exact expInProof_149)
      (fun b hb => liftInProof_38 b (hmem b hb)) (fun b hb => hF' b (hmem b hb))
      (by rw [unfoldFinCasesEq]; exact h3)
    rwa [unfoldFinCasesEq] at this

theorem valuationMapZeroEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) (h : primrecSucc (S.w d g) = 0) :
    S.w d g = S.finsuppStrictBound g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero]
  have h1 := (Valuation.ne_zero_iff (S.w d)).2 hg
  have h0 := (Valuation.ne_zero_iff S.finsuppStrictBound).2 hg
  exact le_antisymm (xLeY_36 h1 h0 h (S.hPrimrecSuccEqZero g) (S.size d g).le)
    (xLeY_36 h0 h1 (S.hPrimrecSuccEqZero g) h (S.size d g).ge)

theorem constMapOfNatEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  apply valuationMapZeroEq
  have h := S.const d 2
  rwa [map_ofNat] at h

theorem xLtY_11 {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  by_contra hc
  exact absurd (leAntisymmZeroLeLe_3 hy (not_lt.1 hc)) (not_le.2 h)

theorem valuationMapZeroLt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hgh
    exact not_lt_zero' hgh
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh)
  apply xLtY_11 ((Valuation.ne_zero_iff _).2 hh)
  rw [S.size, S.size]
  by_contra hc
  exact absurd (xLeY_36 ((Valuation.ne_zero_iff _).2 hh)
    ((Valuation.ne_zero_iff _).2 hg) (S.hPrimrecSuccEqZero h) (S.hPrimrecSuccEqZero g) (not_lt.1 hc)) (not_le.2 hgh)

theorem divEqInvMulMulLeMulRightLe {a b : Γ} (n : Γ) (h : a ≤ b) : a / n ≤ b / n := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_right h _

theorem aLeB_38 {a b n : Γ} (hn : n ≠ 0) (h : a / n ≤ b / n) : a ≤ b := by
  have h' := mul_le_mul_right h n
  rwa [div_eq_inv_mul, div_eq_inv_mul, mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn] at h'

theorem arithmeticStrictBound_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : u 0 ≠ 0)
    (h : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) u < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.1 h
  have hn : maxCoordinateValuation (S.w d) u ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0))))
  have key : ∀ i j, Arithmetic.LevelSeven.pp D S.finsuppStrictBound u i j < Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2 →
      Arithmetic.LevelSeven.pp D (S.w d) u i j < Arithmetic.LevelSeven.pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    unfold Arithmetic.LevelSeven.pp at hij ⊢
    have h1 : S.finsuppStrictBound (u i * u j * subringIdentity D (u i / u j) ^ 7) <
        S.finsuppStrictBound (u c.1 * u c.2 * subringIdentity D (u c.1 / u c.2) ^ 7) := by
      by_contra hh
      exact absurd (divEqInvMulMulLeMulRightLe (maxCoordinateValuation S.finsuppStrictBound u ^ 2) (not_lt.1 hh)) (not_le.2 hij)
    have h2 := valuationMapZeroLt S d h1
    by_contra hle
    exact absurd (aLeB_38 hn (not_lt.1 hle)) (not_le.2 h2)
  unfold Arithmetic.LevelSeven.pairedWronskianRatio at hc ⊢
  exact lt_of_lt_of_le (max_lt (key 0 1 (lt_of_le_of_lt (le_max_left _ _) hc))
    (key 2 3 (lt_of_le_of_lt (le_max_right _ _) hc)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem lamIdentity_132 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    w (lam D (existsFrameFlat b)) = w (lam D b) := by
  have key : ∀ g : F, D g⁻¹ / g⁻¹ = -(D g / g) := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    have h := D.leibniz g g⁻¹
    rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    rw [div_inv_eq_mul, mul_comm, div_eq_inv_mul]
    linear_combination -h
  have e : existsFrameFlat b 1 / existsFrameFlat b 3 = (b 1 / b 3)⁻¹ := by
    rw [inv_div]
    simp [existsFrameFlat]
  simp only [lam, subringIdentity]
  rw [e, key, Valuation.map_neg]

theorem memConsNotMemNilMem_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], ∀ i, ∃ j, b i = u j := by
  intro b hb i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, rfl⟩
  · fin_cases i
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem existsExistsMemEqSupUniv_6 {F : Type} [Field F] (w : Valuation F Γ)
    (u : Fin 4 → F) : ∃ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (b 3) = maxCoordinateValuation w b := by
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (u i)
  have e3Impl : w (sumIdentityUnfoldEq w u 3) = max (w (u 2)) (w (u 3)) := by
    unfold sumIdentityUnfoldEq
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
  have e1 : w (sumIdentityUnfoldEq w u 1) = max (w (u 0)) (w (u 1)) := by
    unfold sumIdentityUnfoldEq
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
  have full : ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (u i0) ≤ w (b 3) → w (b 3) = maxCoordinateValuation w b := by
    intro b hb hle
    refine le_antisymm (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := memConsNotMemNilMem_2 w u b hb i
    rw [hj]
    refine le_trans ?_ hle
    rw [← hi0Impl]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)
  fin_cases i0
  · exact ⟨existsFrameFlat (sumIdentityUnfoldEq w u), by simp, full _ (by simp) (by
      show w (u 0) ≤ w (sumIdentityUnfoldEq w u 1)
      rw [e1]; exact le_max_left _ _)⟩
  · exact ⟨existsFrameFlat (sumIdentityUnfoldEq w u), by simp, full _ (by simp) (by
      show w (u 1) ≤ w (sumIdentityUnfoldEq w u 1)
      rw [e1]; exact le_max_right _ _)⟩
  · exact ⟨sumIdentityUnfoldEq w u, by simp, full (sumIdentityUnfoldEq w u) (by simp) (by
      show w (u 2) ≤ w (sumIdentityUnfoldEq w u 3)
      rw [e3Impl]; exact le_max_left _ _)⟩
  · exact ⟨sumIdentityUnfoldEq w u, by simp, full (sumIdentityUnfoldEq w u) (by simp) (by
      show w (u 3) ≤ w (sumIdentityUnfoldEq w u 3)
      rw [e3Impl]; exact le_max_right _ _)⟩

theorem oneEqLam : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [sumIdentityUnfoldEq (C.S y).finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)], (C.S y).finsuppStrictBound (b 3) = maxCoordinateValuation (C.S y).finsuppStrictBound b →
        if (C.S y).finsuppStrictBound (b 0 + b 1) < (C.S y).finsuppStrictBound (b 1) then
          (C.S y).finsuppStrictBound (b 1 * nonnegativeMaxNonnegative D (C.S y).δ0 b / lam D b) ^ 2 = Θ * (C.S y).finsuppStrictBound (b 1 / b 3)
        else (C.S y).finsuppStrictBound (b 1 / b 3) = Θ := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1 b hb h3
  have hE := oneLtArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hF := oneEqMax_2 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hG3 := oneEqMax hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  obtain ⟨⟨q0, hq0Impl⟩, hB0⟩ := permLeArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y
  have hC := (permGt_2 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y d).1
  have hA := dirEqArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y d
  have hw2Impl := constMapOfNatEq (C.S y) d
  obtain ⟨hDifferentiableOnStrictBound, hAddEqBy_42, hHs, hAnalyticOnNhdEqIsOpenBall⟩ := h1
  have hInsertNotMem : Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u = Θ ^ 28 * L ^ 98 := by
    have hSymbol_6 := arithmeticStrictBound_11 (C.S y) d u (arithmeticLevelSeven_35.ne 0) hE.2
    have hMaxBoundIdentity_4 := maxBound_208 hG K F D u arithmeticLevelSeven_35 ((C.S y).w d) ((C.S y).δ d) (C.q y d) Θ
      (hw2Impl ▸ (C.S y).small) ((C.S y).ap d) (C.frob y d) hC hSymbol_6 hAddEqBy_42 (hDifferentiableOnStrictBound ▸ hL) hΘ (hw2Impl ▸ h2)
      (by
        intro b' hb' h3Impl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact ⟨(hHs h3Impl).1, (hHs h3Impl).2.1, (hHs h3Impl).2.2.1⟩
        · exact ⟨(hAnalyticOnNhdEqIsOpenBall h3Impl).1, (hAnalyticOnNhdEqIsOpenBall h3Impl).2.1, (hAnalyticOnNhdEqIsOpenBall h3Impl).2.2.1⟩)
    obtain ⟨b', hb', h3Impl⟩ := existsExistsMemEqSupUniv_6 ((C.S y).w d) u
    have hH : SubDegLowFlagData D ((C.S y).w d) ((C.S y).δ d) b' Θ ∧ (C.S y).w d (lam D b') = L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact ⟨hHs, hDifferentiableOnStrictBound⟩
      · exact ⟨hAnalyticOnNhdEqIsOpenBall, (lamIdentity_132 D _ _).trans hDifferentiableOnStrictBound⟩
    have hr := hMaxBoundIdentity_4 b' hb' h3Impl
    have h5 := (hH.1 h3Impl).2.2.2.2
    have hX : (C.S y).w d (b' 1 / b' 3) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) (hH.1 h3Impl).1)
    by_cases hc : (C.S y).w d (b' 0 + b' 1) < (C.S y).w d (b' 1)
    · rw [if_pos hc] at hr h5
      rw [hH.2, show ∀ z : Γ, z ^ 56 = (z ^ 2) ^ 28 from fun z => by rw [← pow_mul], h5,
        mul_pow] at hr
      apply mul_right_cancel₀ (pow_ne_zero 28 hX)
      rw [hr]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [if_neg hc] at hr h5
      rw [hr, h5, hH.2]
  have hMaxBoundIdentity_5 := maxBound_208 hG K F D u arithmeticLevelSeven_35 (C.S y).finsuppStrictBound (C.S y).δ0 q0 Θ (C.S y).small
    (C.S y).subgroupEquivIdentity hq0Impl (hB0 q0 hq0Impl).1 hE.2 hE.1 (hF.1 ▸ hL) hΘ h2
    (fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, hG3 b hb h3⟩)
  have hlam : (C.S y).finsuppStrictBound (lam D b) = L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hF.1
    · exact (lamIdentity_132 D _ _).trans hF.1
  have hr := hMaxBoundIdentity_5 b hb h3
  rw [← hA.1, hInsertNotMem, hlam] at hr
  have hPowNePowNeZero_13 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have pointsInProof_14 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : (C.S y).finsuppStrictBound (b 0 + b 1) < (C.S y).finsuppStrictBound (b 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' pointsInProof_14).1 ?_
    apply mul_right_cancel₀ hPowNePowNeZero_13
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' pointsInProof_14).1 ?_
    apply mul_right_cancel₀ hPowNePowNeZero_13
    rw [← hr]

end placeMaxPrimrecSucc

theorem placeMaxPrimrecSucc : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).finsuppStrictBound 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      One D (C.S y).finsuppStrictBound (C.S y).δ0 u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hE := placeMaxPrimrecSucc.oneLtArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hF := placeMaxPrimrecSucc.oneEqMax_2 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hG3 := placeMaxPrimrecSucc.oneEqMax hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hH := placeMaxPrimrecSucc.oneEqMvPolynomial hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hI := placeMaxPrimrecSucc.oneEqLam hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d h2 h1
  have hallImpl : ∀ b ∈ [sumIdentityUnfoldEq (C.S y).finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)], SubDegLowFlagData D (C.S y).finsuppStrictBound (C.S y).δ0 b Θ :=
    fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, hG3 b hb h3, hH b hb h3, hI b hb h3⟩
  exact ⟨hF.1, hE.1, hallImpl _ (by simp), hallImpl _ (by simp)⟩
theorem aEqB_153 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : logLeNatAbs a = logLeNatAbs b)
    (ho : primrecSucc a = primrecSucc b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

def PrimrecSuccLenCondition {F : Type} [Field F] (w w' : Valuation F Γ) (T : Set F) (len : ℝ) : Prop :=
  ∀ g ∈ T, primrecSucc (w' g) = -primrecSucc (w g) ∧ logLeNatAbs (w' g) = logLeNatAbs (w g) - len * primrecSucc (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1)

theorem symbolEq_6 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : PrimrecSuccLenCondition w w' T len) {g : F} (hg : g ∈ T) (ho : primrecSucc (w g) = 0) :
    w' g = w g := by
  by_cases g0Impl : g = 0
  · simp [g0Impl]
  obtain ⟨h1, h2, -⟩ := h g hg
  exact aEqB_153 (by simpa using g0Impl) (by simpa using g0Impl) (by rw [h2, ho]; simp)
    (by rw [h1, ho]; simp)

theorem iffMapDivDivLeOne {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : PrimrecSuccLenCondition w w' T len) {a b : F} (hb : b ≠ 0) (hab : a / b ∈ T) :
    w a ≤ w b ↔ w' a ≤ w' b := by
  have := (h _ hab).2.2
  rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using hb)),
    div_le_one₀ (zero_lt_iff.mpr (by simpa using hb))] at this
  exact this

theorem maxBound_158 {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (hT : PrimrecSuccLenCondition w w' T len) {A B1Impl B2Impl : F} (h1 : B1Impl ≠ 0) (h2 : B2Impl ≠ 0)
    (hm : A ≠ 0 → A / B1Impl ∈ T ∧ A / B2Impl ∈ T) (h : w A ≤ max (w B1Impl) (w B2Impl)) :
    w' A ≤ max (w' B1Impl) (w' B2Impl) := by
  by_cases hA : A = 0
  · simp [hA]
  obtain ⟨m1, prodEqMul⟩ := hm hA
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left ((iffMapDivDivLeOne hT h1 m1).mp h)
  · exact le_max_of_le_right ((iffMapDivDivLeOne hT h2 prodEqMul).mp h)

theorem xEqUnivImage {F : Type} [Field F] (L : List F) {x : F} (hx : x ∈ L) :
    x = 0 ∨ x ∈ univImage 1 L := by
  right
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · show |(if j = i then (1 : ℤ) else 0)| ≤ 1
    split_ifs <;> simp
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem aEqUnivImage {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {a : F}
    (ha : a = 0 ∨ a ∈ univImage N L) : a = 0 ∨ a ∈ univImage M L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem mulEqUnivImage {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ univImage N L) (hb : b = 0 ∨ b ∈ univImage M L) :
    a * b = 0 ∨ a * b ∈ univImage (N + M) L := by
  by_cases a0 : a = 0
  · simp [a0]
  by_cases b0Impl : b = 0
  · simp [b0Impl]
  right
  obtain ⟨e, he, rfl⟩ := ha.resolve_left a0
  obtain ⟨f, hf, rfl⟩ := hb.resolve_left b0Impl
  refine ⟨e + f, fun i => ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : L.get i = 0
  · have e0 : e i = 0 := by
      by_contra hc
      exact a0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    have pairIdentity : f i = 0 := by
      by_contra hc
      exact b0Impl (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    simp [e0, pairIdentity]
  · rw [Pi.add_apply, zpow_add₀ hz]

theorem univImageIdentity_2 {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ univImage N L) : a⁻¹ = 0 ∨ a⁻¹ ∈ univImage N L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · simp [ha]
  · exact Or.inr ⟨-e, fun i => by simpa using he i, by simp [zpow_neg, Finset.prod_inv_distrib]⟩

theorem univImageIdentity_4 {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ univImage N L) (hb : b = 0 ∨ b ∈ univImage M L) :
    a / b = 0 ∨ a / b ∈ univImage (N + M) L := by
  rw [div_eq_mul_inv]; exact mulEqUnivImage ha (univImageIdentity_2 hb)

theorem powEqUnivImage {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ univImage N L) (n : ℕ) : a ^ n = 0 ∨ a ^ n ∈ univImage (n * N) L := by
  induction n with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]; exact mulEqUnivImage ih ha

theorem xMembership_50 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {N : ℕ} {x : F}
    (hx : x = 0 ∨ x ∈ univImage N (Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)))
    (hN : N ≤ 400) (x0 : x ≠ 0) : x ∈ univImageUniv D δ q u :=
  ((aEqUnivImage hN hx).resolve_left x0)

theorem xEqUnivImage_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {x : F} (hx : x ∈ Arithmetic.LevelSeven.rangeEqTop D δ u) :
    x = 0 ∨ x ∈ univImage 1 (Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)) :=
  xEqUnivImage _ (List.mem_append_left _ hx)

theorem arithmeticMembership_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j k : Fin 4) :
    (2 : F) ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ∧ u i ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ∧ u i + u j ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ∧
    subringIdentity D (u i / u j) ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ∧ jjImpl D δ (u i / u k) (u j / u k) ∈ Arithmetic.LevelSeven.rangeEqTop D δ u ∧
    nonnegativeMaxNonnegative D δ u ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := by
  have hA : ∀ x, x ∈ (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++
      List.ofFn (fun j => subringIdentity D (u i / u j)) ++ (List.finRange 4).flatMap fun j =>
        List.ofFn fun k => jjImpl D δ (u i / u k) (u j / u k)) → x ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))), hA _ ?_, hA _ ?_, hA _ ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩
  · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨0, ?_⟩)
    simp [toFunInvFun]

def arithmeticLevelSeven_21 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : List F :=
  Arithmetic.LevelSeven.rangeEqTop D δ u ++
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)

theorem mulIdentity_1063 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g k : F} (g0Impl : g ≠ 0) (mvPolynomialInProof : k ≠ 0) :
    jjImpl D δ (g * k) k - jjImpl D δ g k = (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 := by
  simp only [jjImpl, symbol, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem mvPolynomialLeOne_34 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (degreeEqPow : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    w (mvPolynomialInProof_56 D δ b - jjImpl D δ (b 0 / b 3) (b 1 / b 3) / lam D b) ≤ 1 := by
  set g := b 0 / b 1
  set k := b 1 / b 3
  have g0Impl : g ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have mvPolynomialInProof : k ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hgk : b 0 / b 3 = g * k := by
    have := hb 1; have := hb 3; simp only [g, k]; field_simp
  have hl : lam D b = D k / k := rfl
  rw [mvPolynomialInProof_56, hgk, ← sub_div, ← neg_sub, neg_div, Valuation.map_neg, mulIdentity_1063 D δ g0Impl mvPolynomialInProof, hl]
  by_cases hD : D k = 0
  · simp [hD]
  have e : (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 / (D k / k) =
      (δ (g * k) - g * δ k - k * δ g) / (2 * (g * k)) := by field_simp
  rw [e, map_div₀, map_mul, map_mul]
  have w2Impl : w 2 ≠ 0 := by simpa using h2
  have matrixInProof_104 : w g ≠ 0 := by simpa using g0Impl
  have valuationSubringInProof_3 : w k ≠ 0 := by simpa using mvPolynomialInProof
  rw [div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero w2Impl (mul_ne_zero matrixInProof_104 valuationSubringInProof_3)))]
  exact degreeEqPow.mul g k

theorem powLeMax_73 {F : Type} [Field F] {w : Valuation F Γ} {x y r : F} {c : Γ}
    (hxy : w (x - y) ≤ 1) (h : w (r ^ 2 * x ^ 14) ≤ max c (w r ^ 2)) :
    w (r ^ 2 * y ^ 14) ≤ max c (w r ^ 2) := by
  by_cases hy : w y ≤ 1
  · simp only [map_mul, map_pow]
    exact le_max_of_le_right (mul_le_of_le_one_right' (pow_le_one' hy 14))
  · rw [not_le] at hy
    have e : w x = w y := by
      have := w.map_add_eq_of_lt_left (x := y) (y := x - y) (lt_of_le_of_lt hxy hy)
      rwa [add_sub_cancel] at this
    simp only [map_mul, map_pow] at h ⊢
    rwa [e] at h

theorem iffLeSupMemUniv {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    v (b k) = maxCoordinateValuation v b ↔ ∀ i, v (b i) ≤ v (b k) := by
  constructor
  · intro h i; rw [h]; exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ i)
  · intro h
    exact le_antisymm (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k))
      (Finset.sup_le fun i _ => h i)

theorem keyNotLeEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : PrimrecSuccLenCondition w w' (univImageUniv D δ q u) len) (hu : ∀ i, u i ≠ 0) :
    sumIdentityUnfoldEq w' u = sumIdentityUnfoldEq w u := by
  have key : ∀ i j, (w (u i) < w (u j) ↔ w' (u i) < w' (u j)) := fun i j => by
    rw [← not_le, ← not_le, iffMapDivDivLeOne hT (hu i) (xMembership_50
      (univImageIdentity_4 (xEqUnivImage_2 (arithmeticMembership_5 D δ u j 0 0).2.1)
        (xEqUnivImage_2 (arithmeticMembership_5 D δ u i 0 0).2.1)) (by norm_num)
      (div_ne_zero (hu j) (hu i)))]
  simp only [sumIdentityUnfoldEq, key]

theorem univImage_29 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : PrimrecSuccLenCondition w w' (univImageUniv D δ q u) len) (arithmeticLevelSeven_35 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (memComplSingletonIff : (2 : F) ≠ 0)
    (degreeEqPow : IsHomogeneousSubalgebraCondition 2 w δ) (matrixMemO : IsHomogeneousSubalgebraCondition 2 w' δ) (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0)
    (hX : w (u (π 3)) = maxCoordinateValuation w (u ∘ π) → SubDegLowFlagData D w δ (u ∘ π) Θ → ∃ X : F,
      (X = 0 ∨ X ∈ univImage 8 (arithmeticLevelSeven_21 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * nonnegativeMaxNonnegative D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ))
    (h : SubDegLowFlagData D w δ (u ∘ π) Θ) : SubDegLowFlagData D w' δ (u ∘ π) Θ := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => arithmeticLevelSeven_35.ne _
  have subringDepGt : ∀ i, u (π i) = 0 ∨ u (π i) ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) := fun i =>
    xEqUnivImage_2 (arithmeticMembership_5 D δ u (π i) 0 0).2.1
  have DerivationMvPowerSeriesCondition : (2 : F) = 0 ∨ (2 : F) ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) :=
    xEqUnivImage_2 (arithmeticMembership_5 D δ u 0 0 0).1
  have ZsImpl : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) :=
    xEqUnivImage_2 (arithmeticMembership_5 D δ u (π 0) (π 1) 0).2.2.1
  have hSubringIdentityIdentity_41 : ∀ i j, subringIdentity D (u (π i) / u (π j)) = 0 ∨
      subringIdentity D (u (π i) / u (π j)) ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) := fun i j =>
    xEqUnivImage_2 (arithmeticMembership_5 D δ u (π i) (π j) 0).2.2.2.1
  have hSymbol_31 : jjImpl D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) = 0 ∨
      jjImpl D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) :=
    xEqUnivImage_2 (arithmeticMembership_5 D δ u (π 0) (π 1) (π 3)).2.2.2.2.1
  simp only [SubDegLowFlagData, Function.comp_apply] at h ⊢
  intro hP'
  have hP : w (u (π 3)) = maxCoordinateValuation w (u ∘ π) := by
    have e := (iffLeSupMemUniv w' (u ∘ π) 3).mp hP'
    refine (iffLeSupMemUniv w (u ∘ π) 3).mpr fun i => ?_
    exact (iffMapDivDivLeOne hT (hb 3) (xMembership_50 (univImageIdentity_4 (subringDepGt i) (subringDepGt 3))
      (by norm_num) (div_ne_zero (hb i) (hb 3)))).mpr (e i)
  obtain ⟨X, hXm, xNeZeroIsHomogeneousXNotMem, hInrMvPolynomial, hMvPolynomialEqTotalDegreeX⟩ := hX hP (by simpa only [SubDegLowFlagData, Function.comp_apply] using h)
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := h hP
  have IsCompactIsOpenCondition : X ∈ univImageUniv D δ q u := xMembership_50 hXm (by norm_num) xNeZeroIsHomogeneousXNotMem
  have hPowIdentity_182 : w' X = Θ := (symbolEq_6 hT IsCompactIsOpenCondition (hInrMvPolynomial ▸ hPrimrecSuccEqZero_11)).trans hInrMvPolynomial
  have matrixInProof_154 : u (π 1) / u (π 3) ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hDataConditionGt_3 := univImageIdentity_4 (subringDepGt 1) (subringDepGt 3)
  refine ⟨?_, ?_, ?_, ?_, hMvPolynomialEqTotalDegreeX hPowIdentity_182⟩
  · rw [← hPowIdentity_182]
    refine (iffMapDivDivLeOne hT matrixInProof_154 (xMembership_50 (univImageIdentity_4 hXm hDataConditionGt_3) (by norm_num)
      (div_ne_zero xNeZeroIsHomogeneousXNotMem matrixInProof_154))).mp ?_
    rw [hInrMvPolynomial]; exact c1
  · have B1Impl : (2 : F) ^ 7 * X ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ memComplSingletonIff) (pow_ne_zero _ xNeZeroIsHomogeneousXNotMem)
    have B2Impl : X ^ 7 ≠ 0 := pow_ne_zero _ xNeZeroIsHomogeneousXNotMem
    have monoidAlgebraColIdentity := powEqUnivImage (univImageIdentity_4 ZsImpl (subringDepGt 3)) 7
    have := maxBound_158 hT (A := ((u (π 0) + u (π 1)) / u (π 3)) ^ 7) B1Impl B2Impl
      (fun hA => ⟨xMembership_50 (univImageIdentity_4 monoidAlgebraColIdentity (mulEqUnivImage
        (powEqUnivImage DerivationMvPowerSeriesCondition 7) (powEqUnivImage hXm 4))) (by norm_num) (div_ne_zero hA B1Impl),
        xMembership_50 (univImageIdentity_4 monoidAlgebraColIdentity (powEqUnivImage hXm 7)) (by norm_num)
          (div_ne_zero hA B2Impl)⟩)
      (by simpa only [map_pow, map_mul, hInrMvPolynomial] using c2)
    simpa only [map_pow, map_mul, hPowIdentity_182] using this
  · have B1Impl : (2 : F) ^ 7 * X ^ 4 / (u (π 1) / u (π 3)) ^ 3 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ memComplSingletonIff) (pow_ne_zero _ xNeZeroIsHomogeneousXNotMem)) (pow_ne_zero _ matrixInProof_154)
    have B2Impl : X ^ 7 ≠ 0 := pow_ne_zero _ xNeZeroIsHomogeneousXNotMem
    have hUnivImageIdentity_3 : tA D (u ∘ π) = 0 ∨ tA D (u ∘ π) ∈ univImage 2 (arithmeticLevelSeven_21 D δ q u) :=
      univImageIdentity_4 (hSubringIdentityIdentity_41 0 1) (hSubringIdentityIdentity_41 1 3)
    have monoidAlgebraColIdentity := mulEqUnivImage (univImageIdentity_4 (subringDepGt 0) (subringDepGt 1)) (powEqUnivImage hUnivImageIdentity_3 7)
    have := maxBound_158 hT (A := u (π 0) / u (π 1) * tA D (u ∘ π) ^ 7) B1Impl B2Impl
      (fun hA => ⟨xMembership_50 (univImageIdentity_4 monoidAlgebraColIdentity (univImageIdentity_4 (mulEqUnivImage
        (powEqUnivImage DerivationMvPowerSeriesCondition 7) (powEqUnivImage hXm 4)) (powEqUnivImage hDataConditionGt_3 3)))
          (by norm_num) (div_ne_zero hA B1Impl),
        xMembership_50 (univImageIdentity_4 monoidAlgebraColIdentity (powEqUnivImage hXm 7)) (by norm_num)
          (div_ne_zero hA B2Impl)⟩)
      (by simpa only [map_pow, map_mul, map_div₀, hInrMvPolynomial] using c3Impl)
    simpa only [map_pow, map_mul, map_div₀, hPowIdentity_182] using this
  · have e1 := mvPolynomialLeOne_34 D degreeEqPow memComplSingletonIff (u ∘ π) hb
    have e1' := mvPolynomialLeOne_34 D matrixMemO memComplSingletonIff (u ∘ π) hb
    simp only [Function.comp_apply] at e1 e1'
    set M := jjImpl D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) / lam D (u ∘ π)
    have subringInProof_33 : M = 0 ∨ M ∈ univImage 2 (arithmeticLevelSeven_21 D δ q u) := univImageIdentity_4 hSymbol_31 (hSubringIdentityIdentity_41 1 3)
    have hSymbol_18 := powLeMax_73 e1 ofNatCond
    have B1Impl : (2 : F) ^ 7 ≠ 0 := pow_ne_zero _ memComplSingletonIff
    have B2Impl : (u (π 0) / u (π 1)) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero (hb 0) (hb 1))
    have hSymbol_38 := powEqUnivImage (univImageIdentity_4 (subringDepGt 0) (subringDepGt 1)) 2
    have monoidAlgebraColIdentity := mulEqUnivImage hSymbol_38 (powEqUnivImage subringInProof_33 14)
    have := maxBound_158 hT (A := (u (π 0) / u (π 1)) ^ 2 * M ^ 14) B1Impl B2Impl
      (fun hA => ⟨xMembership_50 (univImageIdentity_4 monoidAlgebraColIdentity (powEqUnivImage DerivationMvPowerSeriesCondition 7)) (by norm_num)
          (div_ne_zero hA B1Impl),
        xMembership_50 (univImageIdentity_4 monoidAlgebraColIdentity hSymbol_38) (by norm_num) (div_ne_zero hA B2Impl)⟩)
      (by simpa only [map_pow] using hSymbol_18)
    refine powLeMax_73 (x := M) ?_ (by simpa only [map_pow] using this)
    rw [Valuation.map_sub_swap]; exact e1'

theorem mapAddOfDistinctValAbsurdEq {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w b) : w a = w b := by
  by_contra hNeInProof
  rw [w.map_add_of_distinct_val hNeInProof] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem uIdentity_30 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (arithmeticLevelSeven_35 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (hc : w (sumIdentityUnfoldEq w u 0 + sumIdentityUnfoldEq w u 1) < w (sumIdentityUnfoldEq w u 1)) (hP : ∀ i, w (sumIdentityUnfoldEq w u i) ≤ w (sumIdentityUnfoldEq w u 3)) :
    sumIdentityUnfoldEq w u = u := by
  have epsInProof_12 : u 2 + u 3 = -(u 0 + u 1) := by
    have := arithmeticLevelSeven_35.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases h01Impl : w (u 1) < w (u 0)
  · have hc' : w (u 1 + u 0) < w (u 0) := by
      by_cases h23 : w (u 3) < w (u 2) <;> simpa [sumIdentityUnfoldEq, h01Impl, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (mapAddOfDistinctValAbsurdEq w hc') (ne_of_lt h01Impl)
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 0 + u 1) < w (u 1) := by simpa [sumIdentityUnfoldEq, h01Impl, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 1) ≤ w (u 2) := by simpa [sumIdentityUnfoldEq, h01Impl, h23, swap_apply_of_ne_of_ne] using hP 1
    have e : w (u 2 + u 3) = w (u 2) := w.map_add_eq_of_lt_left h23
    rw [epsInProof_12, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [sumIdentityUnfoldEq, h01Impl, h23]

theorem uIdentity_40 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (arithmeticLevelSeven_35 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (hc : w (sumIdentityUnfoldEq w u 2 + sumIdentityUnfoldEq w u 3) < w (sumIdentityUnfoldEq w u 3)) (hP : ∀ i, w (sumIdentityUnfoldEq w u i) ≤ w (sumIdentityUnfoldEq w u 1)) :
    sumIdentityUnfoldEq w u = u := by
  have epsInProof_12 : u 2 + u 3 = -(u 0 + u 1) := by
    have := arithmeticLevelSeven_35.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 3 + u 2) < w (u 2) := by
      by_cases h01Impl : w (u 1) < w (u 0) <;> simpa [sumIdentityUnfoldEq, h01Impl, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (mapAddOfDistinctValAbsurdEq w hc') (ne_of_lt h23)
  by_cases h01Impl : w (u 1) < w (u 0)
  · have hc' : w (u 2 + u 3) < w (u 3) := by simpa [sumIdentityUnfoldEq, h01Impl, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 3) ≤ w (u 0) := by simpa [sumIdentityUnfoldEq, h01Impl, h23, swap_apply_of_ne_of_ne] using hP 3
    have e : w (u 0 + u 1) = w (u 0) := w.map_add_eq_of_lt_left h01Impl
    rw [← neg_neg (u 0 + u 1), ← epsInProof_12, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [sumIdentityUnfoldEq, h01Impl, h23]

theorem univImageNeLam {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : PrimrecSuccLenCondition w w' (univImageUniv D δ q u) len) (arithmeticLevelSeven_35 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hn : ¬ w (u (π 0) + u (π 1)) < w (u (π 1))) (h5 : w (u (π 1) / u (π 3)) = Θ) :
    ∃ X : F, (X = 0 ∨ X ∈ univImage 8 (arithmeticLevelSeven_21 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * nonnegativeMaxNonnegative D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ) := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => arithmeticLevelSeven_35.ne _
  have subringDepGt : ∀ i, u (π i) = 0 ∨ u (π i) ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) := fun i =>
    xEqUnivImage_2 (arithmeticMembership_5 D δ u (π i) 0 0).2.1
  have ZsImpl : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) :=
    xEqUnivImage_2 (arithmeticMembership_5 D δ u (π 0) (π 1) 0).2.2.1
  refine ⟨u (π 1) / u (π 3), aEqUnivImage (by norm_num) (univImageIdentity_4 (subringDepGt 1) (subringDepGt 3)),
    div_ne_zero (hb 1) (hb 3), h5, fun h' => ?_⟩
  have s0 : u (π 0) + u (π 1) ≠ 0 := arithmeticLevelSeven_35.off _ _ (π.injective.ne (by decide))
  have hn' : ¬ w' (u (π 0) + u (π 1)) < w' (u (π 1)) := by
    rw [not_lt] at hn ⊢
    exact (iffMapDivDivLeOne hT s0 (xMembership_50 (univImageIdentity_4 (subringDepGt 1) ZsImpl) (by norm_num)
      (div_ne_zero (hb 1) s0))).mp hn
  rw [if_neg hn']; exact h'

theorem univImageNeLam_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ}
    (hT : PrimrecSuccLenCondition w w' (univImageUniv D δ q u) len) (arithmeticLevelSeven_35 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hΘ : Θ ≠ 0)
    (hc : w (u 0 + u 1) < w (u 1)) (h5 : w (u 1 * nonnegativeMaxNonnegative D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3)) :
    ∃ X : F, (X = 0 ∨ X ∈ univImage 8 (arithmeticLevelSeven_21 D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u 0 + u 1) < w' (u 1) then
        w' (u 1 * nonnegativeMaxNonnegative D δ u / lam D u) ^ 2 = Θ * w' (u 1 / u 3)
      else w' (u 1 / u 3) = Θ) := by
  have hb : ∀ i, u i ≠ 0 := arithmeticLevelSeven_35.ne
  have subringDepGt : ∀ i, u i = 0 ∨ u i ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) := fun i =>
    xEqUnivImage_2 (arithmeticMembership_5 D δ u i 0 0).2.1
  have ZsImpl : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) :=
    xEqUnivImage_2 (arithmeticMembership_5 D δ u 0 1 0).2.2.1
  have hUnivImageIdentity_2 : nonnegativeMaxNonnegative D δ u = 0 ∨ nonnegativeMaxNonnegative D δ u ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) :=
    xEqUnivImage_2 (arithmeticMembership_5 D δ u 0 0 0).2.2.2.2.2
  have subringInProof_37 : lam D u = 0 ∨ lam D u ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) :=
    xEqUnivImage_2 (arithmeticMembership_5 D δ u 1 3 0).2.2.2.1
  have matrixInProof_154 : w (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have hDivNeZeroDistinct_13 : w' (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have hValuationIdentity_7 : w ((u 1 * nonnegativeMaxNonnegative D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
    rw [map_div₀, map_pow, h5, mul_div_assoc, div_self matrixInProof_154, mul_one]
  refine ⟨(u 1 * nonnegativeMaxNonnegative D δ u / lam D u) ^ 2 / (u 1 / u 3), univImageIdentity_4 (powEqUnivImage
    (univImageIdentity_4 (mulEqUnivImage (subringDepGt 1) hUnivImageIdentity_2) subringInProof_37) 2) (univImageIdentity_4 (subringDepGt 1) (subringDepGt 3)),
    fun h0 => hΘ (by rw [← hValuationIdentity_7, h0, map_zero]), hValuationIdentity_7, fun h' => ?_⟩
  have s0 : u 0 + u 1 ≠ 0 := arithmeticLevelSeven_35.off 0 1 (by decide)
  have hc' : w' (u 0 + u 1) < w' (u 1) := by
    rw [← not_le] at hc ⊢
    rwa [← iffMapDivDivLeOne hT s0 (xMembership_50 (univImageIdentity_4 (subringDepGt 1) ZsImpl) (by norm_num)
      (div_ne_zero (hb 1) s0))]
  rw [if_pos hc']
  rw [map_div₀, map_pow] at h'
  rw [← h', div_mul_cancel₀ _ hDivNeZeroDistinct_13]

theorem oneInProof_5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {L Θ : Γ}
    (hT : PrimrecSuccLenCondition w w' (univImageUniv D δ q u) len) (arithmeticLevelSeven_35 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (memComplSingletonIff : (2 : F) ≠ 0)
    (degreeEqPow : IsHomogeneousSubalgebraCondition 2 w δ) (matrixMemO : IsHomogeneousSubalgebraCondition 2 w' δ) (hL : L ≠ 0) (hIcoMembership_2 : primrecSucc L = 0) (hΘ : Θ ≠ 0)
    (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0)
    (hopen : sumIdentityUnfoldEq w u = u → w (u 1) = maxCoordinateValuation w u → w (u 2 + u 3) < w (u 3) →
      SubDegLowFlagData D w' δ (existsFrameFlat u) Θ)
    (h : One D w δ u L Θ) : One D w' δ u L Θ := by
  have hu := arithmeticLevelSeven_35.ne
  unfold Arithmetic.LevelSeven.One at h ⊢
  obtain ⟨hL1Impl, hs, expInProof_149, hH2⟩ := h
  have hLtIrreflStrictBound := keyNotLeEq hT hu
  rw [hLtIrreflStrictBound]
  set π : Perm (Fin 4) := (if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1) with mvPolynomialSubalgebraOpens
  have hπ : sumIdentityUnfoldEq w u = u ∘ π := by simp only [sumIdentityUnfoldEq, mvPolynomialSubalgebraOpens, Perm.coe_mul]
  have subringDepGt : ∀ i, u i = 0 ∨ u i ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) := fun i =>
    xEqUnivImage_2 (arithmeticMembership_5 D δ u i 0 0).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hπ] at hL1Impl ⊢
    have analyticAtInProof : lam D (u ∘ π) ≠ 0 := fun h0 => hL (by rw [← hL1Impl, h0, map_zero])
    have hLamEqXMembership : lam D (u ∘ π) ∈ univImageUniv D δ q u := xMembership_50 (x := lam D (u ∘ π))
      (xEqUnivImage_2 (arithmeticMembership_5 D δ u (π 1) (π 3) 0).2.2.2.1) (by norm_num) analyticAtInProof
    exact (symbolEq_6 hT hLamEqXMembership (by rw [hL1Impl]; exact hIcoMembership_2)).trans hL1Impl
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hs' : w (u 0 + u 1) < w (u k) := by unfold maxCoordinateValuation at hs; rwa [hk] at hs
    have s0 : u 0 + u 1 ≠ 0 := arithmeticLevelSeven_35.off 0 1 (by decide)
    have ZsImpl : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ univImage 1 (arithmeticLevelSeven_21 D δ q u) :=
      xEqUnivImage_2 (arithmeticMembership_5 D δ u 0 1 0).2.2.1
    have h' : w' (u 0 + u 1) < w' (u k) := by
      rw [← not_le] at hs' ⊢
      rwa [← iffMapDivDivLeOne hT s0 (xMembership_50 (univImageIdentity_4 (subringDepGt k) ZsImpl)
        (by norm_num) (div_ne_zero (hu k) s0))]
    exact lt_of_lt_of_le h' (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
  · rw [hπ] at expInProof_149 ⊢
    refine univImage_29 π hT arithmeticLevelSeven_35 memComplSingletonIff degreeEqPow matrixMemO hPrimrecSuccEqZero_11 (fun hP hh => ?_) expInProof_149
    obtain ⟨-, -, -, -, ofNatCond_2⟩ := hh hP
    simp only [Function.comp_apply] at ofNatCond_2
    by_cases hcondImpl : w (u (π 0) + u (π 1)) < w (u (π 1))
    · rw [if_pos hcondImpl] at ofNatCond_2
      have e : sumIdentityUnfoldEq w u = u := uIdentity_30 arithmeticLevelSeven_35 w (by rw [hπ]; exact hcondImpl)
        (by rw [hπ]; exact (iffLeSupMemUniv w (u ∘ π) 3).mp hP)
      have hu' : u ∘ π = u := hπ.symm.trans e
      have condInr : ∀ i, u (π i) = u i := fun i => congrFun hu' i
      simp only [condInr, hu'] at hcondImpl ofNatCond_2 ⊢
      exact univImageNeLam_2 hT arithmeticLevelSeven_35 hΘ hcondImpl ofNatCond_2
    · rw [if_neg hcondImpl] at ofNatCond_2
      exact univImageNeLam π hT arithmeticLevelSeven_35 hcondImpl ofNatCond_2
  · set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with hCEqAdd
    have hc0 : (π * c) 0 = π 2 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc1 : (π * c) 1 = π 3 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc2Impl : (π * c) 2 = π 0 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc3 : (π * c) 3 = π 1 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc : existsFrameFlat (u ∘ π) = u ∘ ⇑(π * c) := by
      funext i; fin_cases i <;> simp [existsFrameFlat, hCEqAdd, swap_apply_of_ne_of_ne]
    by_cases hO : w (sumIdentityUnfoldEq w u 2 + sumIdentityUnfoldEq w u 3) < w (sumIdentityUnfoldEq w u 3) ∧
        ∀ i, w (sumIdentityUnfoldEq w u i) ≤ w (sumIdentityUnfoldEq w u 1)
    · have e := uIdentity_40 arithmeticLevelSeven_35 w hO.1 hO.2
      rw [e] at hO ⊢
      exact hopen e ((iffLeSupMemUniv w u 1).mpr hO.2) hO.1
    · rw [hπ, hc] at hH2 ⊢
      refine univImage_29 (π * c) hT arithmeticLevelSeven_35 memComplSingletonIff degreeEqPow matrixMemO hPrimrecSuccEqZero_11 (fun hP hh => ?_) hH2
      obtain ⟨-, -, -, -, ofNatCond_2⟩ := hh hP
      simp only [Function.comp_apply] at ofNatCond_2
      have hP' := (iffLeSupMemUniv w (u ∘ ⇑(π * c)) 3).mp hP
      simp only [Function.comp_apply, hc0, hc1, hc3] at hP' ofNatCond_2 ⊢
      have hcondImpl : ¬ w (u (π 2) + u (π 3)) < w (u (π 3)) := by
        intro hcondImpl
        apply hO
        rw [hπ]
        refine ⟨hcondImpl, fun i => ?_⟩
        fin_cases i
        · exact hP' 2
        · exact hP' 3
        · exact hP' 0
        · exact hP' 1
      rw [if_neg hcondImpl] at ofNatCond_2
      have := univImageNeLam (Θ := Θ) (w' := w') (π * c) hT arithmeticLevelSeven_35
        (by simpa only [hc0, hc1] using hcondImpl) (by simpa only [hc1, hc3] using ofNatCond_2)
      simpa only [hc0, hc1, hc3] using this

namespace placeMaxPrimrecSucc_2

theorem arithmeticStrictBound_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (arithmeticLevelSeven_35 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ : F → F) (Θ : Γ) (h2 : w 2 < 1)
    (hTBound_3 : Θ ≤ w 2) (hl : w (lam D u) ≠ 0) (hP : w (u 1) = maxCoordinateValuation w u)
    (hc : w (u 2 + u 3) < w (u 3)) (h : SubDegLowFlagData D w δ (existsFrameFlat u) Θ) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  have hu : ∀ i, u i ≠ 0 := arithmeticLevelSeven_35.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := arithmeticLevelSeven_35.eq
    simpa [Fin.sum_univ_four] using this
  have hle : ∀ i, w (u i) ≤ w (u 1) := (iffLeSupMemUniv w u 1).mp hP
  have h23 : w (u 2) = w (u 3) := mapAddOfDistinctValAbsurdEq w hc
  have hs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have h01Impl : w (u 0) = w (u 1) := by
    apply mapAddOfDistinctValAbsurdEq w
    rw [hs, Valuation.map_neg]
    exact lt_of_lt_of_le hc (hle 3)
  have hPa : w (existsFrameFlat u 3) = maxCoordinateValuation w (existsFrameFlat u) := by
    refine (iffLeSupMemUniv w (existsFrameFlat u) 3).mpr fun i => ?_
    fin_cases i <;> simp [existsFrameFlat, hle]
  obtain ⟨c1, -, c3Impl, -, -⟩ := h hPa
  have hCardEqGcongr : Θ ≤ w (u 3 / u 1) := c1
  have hDistEqBy : w (u 2 / u 3 * (subringIdentity D (u 2 / u 3) / subringIdentity D (u 3 / u 1)) ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (u 3 / u 1) ^ 3) (Θ ^ 7) := c3Impl
  set algebraMapIdentity_3 := subringIdentity D (u 2 / u 3) / subringIdentity D (u 3 / u 1) with htc
  have hlam : lam D u ≠ 0 := fun h0 => hl (by rw [h0, map_zero])
  have hMulEqBy_86 : D (u 1 / u 3) ≠ 0 := by
    intro h0; apply hlam; simp [lam, subringIdentity, h0]
  have hSubringIdentityEqLam_4 : subringIdentity D (u 3 / u 1) = -lam D u := by
    have h1 := hu 1
    have h3 := hu 3
    have e1 : (u 1 / u 3) * (u 3 / u 1) = 1 := by field_simp
    have e2 := congrArg D e1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e2
    simp only [lam, subringIdentity]
    field_simp
    field_simp at e2
    linear_combination e2
  have hSubringIdentityEqLam_3 : subringIdentity D (u 2 / u 3) = -(algebraMapIdentity_3 * lam D u) := by
    rw [htc, hSubringIdentityEqLam_4]; field_simp
  have h0 := hu 0
  have h1 := hu 1
  have h2' := hu 2
  have h3 := hu 3
  have hCastSuccIdentity : D (u 3 / u 1) = -(u 3 / u 1 * lam D u) := by
    have e : D (u 3 / u 1) = u 3 / u 1 * subringIdentity D (u 3 / u 1) := by simp only [subringIdentity]; field_simp
    rw [hSubringIdentityEqLam_4] at e
    linear_combination e
  have isHomogeneousTotalDegree_4 : D (u 2 / u 3) = -(u 2 / u 3 * (algebraMapIdentity_3 * lam D u)) := by
    have e : D (u 2 / u 3) = u 2 / u 3 * subringIdentity D (u 2 / u 3) := by simp only [subringIdentity]; field_simp
    rw [hSubringIdentityEqLam_3] at e
    linear_combination e
  set Z := (u 2 + u 3) / u 3 + u 2 / u 3 * algebraMapIdentity_3 with hZImpl
  have e0 : u 0 / u 1 = -1 - u 2 / u 3 * (u 3 / u 1) - u 3 / u 1 := by
    field_simp; linear_combination hsum
  have hLamIdentity_45 : D (u 0 / u 1) = u 3 / u 1 * lam D u * Z := by
    rw [e0, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, hCastSuccIdentity, isHomogeneousTotalDegree_4, hZImpl]
    field_simp; ring
  have hSubringIdentityEqLam_2 : subringIdentity D (u 0 / u 1) = u 3 / u 0 * lam D u * Z := by
    simp only [subringIdentity]; rw [hLamIdentity_45]; field_simp
  have kInProof : 0 < w (u 3 / u 1) := by
    rw [zero_lt_iff]; simpa using div_ne_zero h3 h1
  have algebraMapInProof_148 : w (u 3 / u 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using h1))]; exact hle 3
  have hPowEqBy_659 : w algebraMapIdentity_3 ^ 7 < 1 := by
    have e : w (u 2 / u 3 * algebraMapIdentity_3 ^ 7) = w algebraMapIdentity_3 ^ 7 := by
      rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul, map_pow]
    rw [e] at hDistEqBy
    refine lt_of_le_of_lt hDistEqBy (max_lt ?_ ?_)
    · rw [mul_div_assoc]
      have hq : Θ ^ 4 / w (u 3 / u 1) ^ 3 ≤ 1 := by
        rw [div_le_one₀ (pow_pos kInProof 3)]
        calc Θ ^ 4 ≤ w (u 3 / u 1) ^ 4 := pow_le_pow_left₀ zero_le hCardEqGcongr 4
          _ = w (u 3 / u 1) ^ 3 * w (u 3 / u 1) := pow_succ _ 3
          _ ≤ w (u 3 / u 1) ^ 3 * 1 := mul_le_mul_of_nonneg_left algebraMapInProof_148 zero_le
          _ = _ := mul_one _
      calc w 2 ^ 7 * (Θ ^ 4 / w (u 3 / u 1) ^ 3) ≤ w 2 ^ 7 * 1 :=
            mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hTBound_3 7) (pow_lt_one₀ zero_le h2 (by norm_num))
  have hByIdentity_173 : w algebraMapIdentity_3 < 1 := by
    by_contra hh
    exact absurd hPowEqBy_659 (not_lt.mpr (one_le_pow₀ (not_lt.mp hh)))
  have hPosOfMulPosRightIdentity : 0 < w (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7) / maxCoordinateValuation w u ^ 2 := by
    have hn : maxCoordinateValuation w u ≠ 0 := by rw [← hP]; simpa using h1
    have hp : u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7 ≠ 0 := by
      have : subringIdentity D (u 1 / u 3) ≠ 0 := hlam
      exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ this)
    rw [zero_lt_iff]
    exact div_ne_zero (by simpa using hp) (pow_ne_zero _ hn)
  have epsInProof_12 : u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7 =
      (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7) * (-(u 2 / u 1) * algebraMapIdentity_3 ^ 7) := by
    rw [hSubringIdentityEqLam_3]; simp only [lam]; field_simp
  have hAddIdentity_179 : w (-(u 2 / u 1) * algebraMapIdentity_3 ^ 7) < 1 := by
    rw [map_mul, Valuation.map_neg, map_div₀, h23, map_pow]
    calc w (u 3) / w (u 1) * w algebraMapIdentity_3 ^ 7 ≤ 1 * w algebraMapIdentity_3 ^ 7 :=
          mul_le_mul_of_nonneg_right (by rw [← map_div₀]; exact algebraMapInProof_148) zero_le
      _ = w algebraMapIdentity_3 ^ 7 := one_mul _
      _ < 1 := hPowEqBy_659
  have hNonnegativeEqLeMaxRight : pp D w u 2 3 < pp D w u 1 3 := by
    unfold pp
    rw [epsInProof_12, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right hPosOfMulPosRightIdentity hAddIdentity_179
  have hPermIdentity : u 0 * u 1 * subringIdentity D (u 0 / u 1) ^ 7 =
      (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7) * ((u 3 / u 0) ^ 6 * Z ^ 7) := by
    rw [hSubringIdentityEqLam_2]; simp only [lam]; field_simp
  have hasStrictFDerivAtInProof : w Z < 1 := by
    calc w Z ≤ max (w ((u 2 + u 3) / u 3)) (w (u 2 / u 3 * algebraMapIdentity_3)) := Valuation.map_add _ _ _
      _ < 1 := by
        refine max_lt ?_ ?_
        · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (by simpa using h3))]; exact hc
        · rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul]; exact hByIdentity_173
  have hMapDivIdentity_6 : w ((u 3 / u 0) ^ 6 * Z ^ 7) < 1 := by
    rw [map_mul, map_pow, map_pow]
    have : w (u 3 / u 0) ≤ 1 := by rw [map_div₀, h01Impl, ← map_div₀]; exact algebraMapInProof_148
    calc w (u 3 / u 0) ^ 6 * w Z ^ 7 ≤ 1 * w Z ^ 7 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le this) zero_le
      _ = w Z ^ 7 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le hasStrictFDerivAtInProof (by norm_num)
  have invPosCastPosLt : pp D w u 0 1 < pp D w u 1 3 := by
    unfold pp
    rw [hPermIdentity, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right hPosOfMulPosRightIdentity hMapDivIdentity_6
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.LevelSeven.maxWronskianRatio
  exact lt_of_lt_of_le (max_lt invPosCastPosLt hNonnegativeEqLeMaxRight)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))

theorem oneStrictBound_88 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hs : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have e : S.w d 2 = S.finsuppStrictBound 2 := by
    apply aEqB_153 ((Valuation.ne_zero_iff _).mpr memComplSingletonIff)
      ((Valuation.ne_zero_iff _).mpr memComplSingletonIff) (S.size d 2)
    rw [S.hPrimrecSuccEqZero]
    simpa [map_ofNat] using S.const d 2
  rw [e]
  exact hs

theorem arithmeticLevelSeven_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (π : Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ π) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp π u
  ne i := h.ne (π i)
  off i j hij := h.off (π i) (π j) (π.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨π.symm i, π.symm j, by simpa using hij⟩

theorem arithmeticLeMax_2 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) :
    Arithmetic.LevelSeven.isUnitIffEval w v E ≤ max (Arithmetic.LevelSeven.isUnitIffEval w v E') (Arithmetic.LevelSeven.isUnitIffEval w v (E - E')) := by
  have key : ∀ X, Arithmetic.LevelSeven.isUnitIffEval w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold Arithmetic.LevelSeven.isUnitIffEval
    rw [mul_div_right_comm, map_mul, map_pow]
  have hm : Monotone fun x : Γ => (w ((∏ i, v i) ^ 2 / v 0) * x ^ 7) ^ 7 := by
    intro a b hab
    dsimp only
    gcongr
  have hE : w E ≤ max (w E') (w (E - E')) := by
    have := w.map_add E' (E - E')
    rwa [add_sub_cancel] at this
  rw [key, key, key]
  exact (hm hE).trans hm.map_max.le


theorem dirGt : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir) (σ : Perm (Fin 4)),
      SubmoduleCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y d σ τ E hE
  have h2 := oneStrictBound_88 (C.S y) d
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hπ : (u ∘ ⇑σ) ∘ ⇑τ = u ∘ ⇑(σ * τ) := rfl
  rw [hπ] at hE ⊢
  have hS := hG.1.2.1 K F D u arithmeticLevelSeven_35 _ _ _ h2 hap hfr
  rw [hS.2.1 σ]
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = (σ * τ) 0 ∧
      Arithmetic.LevelSeven.GamEquivCondition D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ ⇑c.1) c.2 :=
    ⟨(σ * τ, E), rfl, hE⟩
  have hValuationLeOne := (hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C).2 y d ((σ * τ) 0)
  unfold Arithmetic.LevelSeven.normedFieldEqNorm at hValuationLeOne
  rw [dif_pos hex] at hValuationLeOne
  obtain ⟨hc0, hc⟩ := hex.choose_spec
  have hN := (hG.1.2.2.2.1 K F D (u ∘ ⇑(σ * τ)) (arithmeticLevelSeven_23 arithmeticLevelSeven_35 _) _ _ _ h2 hap
    hfr).2 E hE
  have hρ : ((σ * τ)⁻¹ * hex.choose.1) 0 = 0 := by
    rw [Perm.mul_apply, hc0]
    exact Equiv.symm_apply_apply (σ * τ) 0
  have hcomp :
      (u ∘ ⇑(σ * τ)) ∘ ⇑((σ * τ)⁻¹ * hex.choose.1) = u ∘ ⇑hex.choose.1 := by
    funext i
    simp [Perm.mul_apply]
  have h1 := hN.2 ((σ * τ)⁻¹ * hex.choose.1) hex.choose.2 hρ (by rw [hcomp]; exact hc)
  rw [hS.2.1 (σ * τ)] at h1
  have heq : Arithmetic.LevelSeven.isUnitIffEval ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2 =
      Arithmetic.LevelSeven.isUnitIffEval ((C.S y).w d) (u ∘ ⇑hex.choose.1) hex.choose.2 := by
    simp only [Arithmetic.LevelSeven.isUnitIffEval, Function.comp_apply, Equiv.prod_comp, hc0]
  have hpos : 0 < Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.mpr hS.1
  calc _ ≤ max (Arithmetic.LevelSeven.isUnitIffEval ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2)
        (Arithmetic.LevelSeven.isUnitIffEval ((C.S y).w d) (u ∘ ⇑(σ * τ)) (E - hex.choose.2)) :=
        arithmeticLeMax_2 _ _ _ _
    _ ≤ (C.S y).w d 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u :=
        max_le (heq ▸ hValuationLeOne) h1
    _ < _ := mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le' h2 (by norm_num))

theorem arithmeticLevelSeven_27 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (arithmeticLevelSeven_35 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) := by
  obtain ⟨heq, hNeInProof, hoff, i, j, hij⟩ := arithmeticLevelSeven_35
  refine ⟨?_, fun k => hNeInProof (σ k), fun k l h => hoff (σ k) (σ l) (σ.injective.ne h),
    σ.symm i, σ.symm j, by simpa using hij⟩
  show ∑ k, u (σ k) = 0
  rw [Equiv.sum_comp σ u]
  exact heq

theorem univIdentity_68 (f : Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem univIdentity_67 (g : Fin 4 → Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2)) =
      Finset.univ.sup fun c : Fin 4 × Fin 4 => g c.1 c.2 := by
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem univIdentityEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u :=
  univIdentity_68 (fun i => w (u i)) σ

theorem arithmeticIdentity_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    Arithmetic.LevelSeven.pp D w (u ∘ σ) i j = Arithmetic.LevelSeven.pp D w u (σ i) (σ j) := by
  unfold Arithmetic.LevelSeven.pp
  rw [univIdentityEq_2]
  rfl

theorem arithmeticIdentity_56 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [arithmeticIdentity_34]
  exact univIdentity_67 (fun i j => Arithmetic.LevelSeven.pp D w u i j) σ

theorem placeMaxSubmonoidEnd : placeMax → submonoidEnd_2 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → BoundMaxOfFnData w δ q → SubmoduleCondition D w δ q u → SubmoduleCondition D w δ q (existsFrameFlat u) →
    Arithmetic.LevelSeven.CondSuccCondition D w u → w (nonnegativeMaxNonnegative D δ (existsFrameFlat u)) = w (nonnegativeMaxNonnegative D δ u) := by
  intro hG K F _ _ _ _ _ D u arithmeticLevelSeven_35 w δ q h2 hA hF hIcoMembership_2 symbolInProof_10 hN
  have hSymbol_14 := hG.1.2.2.2.2.2
  have liftCondition_216 := hG.1.2.1
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with hCEqAdd
  have hac : existsFrameFlat u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [existsFrameFlat, hCEqAdd, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc2Impl : c 2 = 0 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
  rw [hac] at symbolInProof_10 ⊢
  have hArithmeticIdentity_44 : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ c) := arithmeticLevelSeven_27 arithmeticLevelSeven_35 c
  have epsInProof_12 : u 2 + u 3 = -(u 0 + u 1) := by
    have := arithmeticLevelSeven_35.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have hnA : maxCoordinateValuation w (u ∘ c) = maxCoordinateValuation w u := univIdentityEq_2 w u c
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ c) = Arithmetic.LevelSeven.maxWronskianRatio D w u := arithmeticIdentity_56 D w u c
  have hnn : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ c) = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [arithmeticIdentity_34, arithmeticIdentity_34, hc0, hc1, hc2Impl, hc3]
    exact max_comm _ _
  have hscImpl : smallerPairValuationRatio w (u ∘ c) = smallerPairValuationRatio w u := by
    unfold smallerPairValuationRatio
    rw [hnA]
    simp only [Function.comp_apply, hc0, hc1, hc2Impl, hc3]
    rw [min_comm]
  have hNoetherian : Arithmetic.LevelSeven.CondSuccCondition D w (u ∘ c) := by
    obtain ⟨h1, h2', h3⟩ := hN
    refine ⟨by rw [hnn, hep]; exact h1, ?_, ?_⟩
    · simp only [Function.comp_apply, hc0, hc1]
      rw [epsInProof_12, Valuation.map_neg]; exact h3
    · simp only [Function.comp_apply, hc0, hc1, hc3]
      rw [epsInProof_12, Valuation.map_neg]; exact h2'
  obtain ⟨hR, -⟩ := (hSymbol_14 K F D u arithmeticLevelSeven_35 w δ q h2 hA hF hIcoMembership_2 hN.1).2.2 hN
  obtain ⟨hRA, -⟩ := (hSymbol_14 K F D (u ∘ c) hArithmeticIdentity_44 w δ q h2 hA hF symbolInProof_10
    (by rw [hnn, hep]; exact hN.1)).2.2 hNoetherian
  obtain ⟨hR0Impl, hnnInProof, -⟩ := liftCondition_216 K F D u arithmeticLevelSeven_35 w δ q h2 hA hF
  have hjs : Arithmetic.LevelSeven.maxNonnegative D w δ u = Arithmetic.LevelSeven.maxNonnegative D w δ (u ∘ c) := by
    have e : (smallerPairValuationRatio w u * Arithmetic.LevelSeven.maxWronskianRatio D w u) ^ 6 * Arithmetic.LevelSeven.maxNonnegative D w δ u ^ 8 =
        (smallerPairValuationRatio w u * Arithmetic.LevelSeven.maxWronskianRatio D w u) ^ 6 * Arithmetic.LevelSeven.maxNonnegative D w δ (u ∘ c) ^ 8 := by
      rw [← hR, ← hnnInProof c, hRA, hscImpl, hep]
    have h0 : (smallerPairValuationRatio w u * Arithmetic.LevelSeven.maxWronskianRatio D w u) ^ 6 ≠ 0 := by
      intro h0; apply hR0Impl; rw [hR, h0, zero_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (mul_left_cancel₀ h0 e)
  unfold Arithmetic.LevelSeven.maxNonnegative at hjs
  rw [if_pos hN, if_pos hNoetherian, hnA] at hjs
  have hP : (∏ i, (u ∘ c) i) = ∏ i, u i := Equiv.prod_comp c u
  rw [hP, map_mul, map_mul, map_pow, map_pow] at hjs
  have hLtOfLtOfLeDistinct_2 : maxCoordinateValuation w u ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))))
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (arithmeticLevelSeven_35.ne 0))
  have hpr : w (∏ i, u i) ≠ 0 :=
    (Valuation.ne_zero_iff w).mpr (Finset.prod_ne_zero_iff.mpr fun i _ => arithmeticLevelSeven_35.ne i)
  have e7Impl := mul_left_cancel₀ hpr (mul_right_cancel₀ hLtOfLtOfLeDistinct_2 hjs)
  exact ((pow_left_inj₀ zero_le zero_le (by norm_num)).mp e7Impl).symm

theorem subringIdentityMembership_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (a b : Fin 4 × Fin 4)
    (ha : u a.1 * u a.2 * subringIdentity D (u a.1 / u a.2) ^ 7 ≠ 0)
    (hb : u b.1 * u b.2 * subringIdentity D (u b.1 / u b.2) ^ 7 ≠ 0) :
    u b.1 * u b.2 * subringIdentity D (u b.1 / u b.2) ^ 7 / (u a.1 * u a.2 * subringIdentity D (u a.1 / u a.2) ^ 7) ∈
      univImageUniv D δ q u := by
  have subringDepGt := fun i => xEqUnivImage_2 (q := q) (arithmeticMembership_5 D δ u i 0 0).2.1
  have hSymbol_29 := fun i j => xEqUnivImage_2 (q := q) (arithmeticMembership_5 D δ u i j 0).2.2.2.1
  have MvPolynomialAevalCondition_8 := fun i j => mulEqUnivImage (mulEqUnivImage (subringDepGt i) (subringDepGt j))
    (powEqUnivImage (hSymbol_29 i j) 7)
  exact xMembership_50 (univImageIdentity_4 (MvPolynomialAevalCondition_8 b.1 b.2) (MvPolynomialAevalCondition_8 a.1 a.2)) (by norm_num)
    (div_ne_zero hb ha)

theorem arithmeticStrictBound_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : PrimrecSuccLenCondition w w' (univImageUniv D δ q u) len) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4) (h : Arithmetic.LevelSeven.pp D w u a.1 a.2 < Arithmetic.LevelSeven.pp D w u b.1 b.2) :
    Arithmetic.LevelSeven.pp D w' u a.1 a.2 < Arithmetic.LevelSeven.pp D w' u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, Arithmetic.LevelSeven.pp D v u a.1 a.2 < Arithmetic.LevelSeven.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * subringIdentity D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * subringIdentity D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold Arithmetic.LevelSeven.pp
    have h0 : 0 < maxCoordinateValuation v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  have hb : u b.1 * u b.2 * subringIdentity D (u b.1 / u b.2) ^ 7 ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact not_lt_zero h
  by_cases ha : u a.1 * u a.2 * subringIdentity D (u a.1 / u a.2) ^ 7 = 0
  · rw [ha, map_zero]
    exact zero_lt_iff.mpr (by simpa using hb)
  · rw [← not_le] at h ⊢
    rwa [← iffMapDivDivLeOne hT ha (subringIdentityMembership_3 D δ q u a b ha hb)]

theorem arithmeticLevelSeven_24 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : PrimrecSuccLenCondition w w' (univImageUniv D δ q u) len) (arithmeticLevelSeven_35 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (h : Arithmetic.LevelSeven.CondSuccCondition D w u) : Arithmetic.LevelSeven.CondSuccCondition D w' u := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu := arithmeticLevelSeven_35.ne
  have subringInProof_89 : u 0 + u 1 ≠ 0 := arithmeticLevelSeven_35.off 0 1 (by decide)
  have ZsImpl := xEqUnivImage_2 (q := q) (arithmeticMembership_5 D δ u 0 1 0).2.2.1
  have tr : ∀ i, w (u 0 + u 1) < w (u i) → w' (u 0 + u 1) < w' (u i) := by
    intro i hi
    rw [← not_le] at hi ⊢
    rwa [← iffMapDivDivLeOne hT subringInProof_89 (xMembership_50 (univImageIdentity_4
      (xEqUnivImage_2 (q := q) (arithmeticMembership_5 D δ u i 0 0).2.1) ZsImpl) (by norm_num)
      (div_ne_zero (hu i) subringInProof_89))]
  refine ⟨?_, tr 1 h2, tr 3 h3⟩
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.LevelSeven.maxWronskianRatio at h1 ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h1
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (arithmeticStrictBound_4 hT hu (0, 1) c hc.1)
    (arithmeticStrictBound_4 hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w' u c.1 c.2)
      (Finset.mem_univ c))

theorem primrecSuccConstLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 ∧ S.finsuppStrictBound 2 < 1 := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : (2 : F) = 0
    · simp [h0]
    have hc : primrecSucc (S.w d 2) = 0 := by
      have := S.const d 2
      rwa [map_ofNat] at this
    exact aEqB_153 (by simpa using h0) (by simpa using h0) (S.size d 2)
      (by rw [hc, S.hPrimrecSuccEqZero])
  · have := S.small
    simpa [Nat.cast_ofNat] using this

theorem subringIdentityIdentity_174 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : subringIdentity D x⁻¹ = -subringIdentity D x := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem powIff_77 (a b J L Θ : Γ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (b * J / L) ^ 2 = Θ * (b / a) ↔ (a * J / L) ^ 2 / (a / b) = Θ := by
  rw [div_eq_iff (div_ne_zero ha hb)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> exact h

theorem lamIff_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (Θ : Γ)
    (hj : w (nonnegativeMaxNonnegative D δ (existsFrameFlat u)) = w (nonnegativeMaxNonnegative D δ u)) :
    w (u 3 * nonnegativeMaxNonnegative D δ (existsFrameFlat u) / lam D (existsFrameFlat u)) ^ 2 = Θ * w (u 3 / u 1) ↔
      w ((u 1 * nonnegativeMaxNonnegative D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
  have h13 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hl : lam D (existsFrameFlat u) = -lam D u := by
    show subringIdentity D (u 3 / u 1) = -subringIdentity D (u 1 / u 3)
    rw [← inv_div]
    exact subringIdentityIdentity_174 D h13
  rw [hl, div_neg, Valuation.map_neg]
  simp only [map_div₀, map_mul, map_pow, hj]
  exact powIff_77 _ _ _ _ _ ((Valuation.ne_zero_iff w).mpr (hu 1))
    ((Valuation.ne_zero_iff w).mpr (hu 3))

end placeMaxPrimrecSucc_2

theorem addStrictBound_22 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).finsuppStrictBound 2 → Θ ≤ (C.S y').finsuppStrictBound 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → sumIdentityUnfoldEq ((C.S y).w d) u = u →
      (C.S y).w d (u 1) = maxCoordinateValuation ((C.S y).w d) u → (C.S y).w d (u 2 + u 3) < (C.S y).w d (u 3) →
      SubDegLowFlagData D ((C.S y').w d') ((C.S y').δ d') (existsFrameFlat u) Θ := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d y' d' hE h2 h2' h1 e hP hc
  obtain ⟨hδ, hq, len, -, hTe⟩ := C.edge _ _ hE
  have hT : PrimrecSuccLenCondition ((C.S y).w d) ((C.S y').w d')
      (univImageUniv D ((C.S y).δ d) (C.q y d) u) len := hTe
  have hLe_2 : (C.S y).δ d = (C.S y').δ d' := hδ
  have hq' : C.q y d = C.q y' d' := hq
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  obtain ⟨hSymbol_66, hSymbol_80⟩ := placeMaxPrimrecSucc_2.primrecSuccConstLt (C.S y) d
  obtain ⟨hSymbol_74, hSymbol_83⟩ := placeMaxPrimrecSucc_2.primrecSuccConstLt (C.S y') d'
  have hw2Impl : (C.S y).w d 2 < 1 := hSymbol_66 ▸ hSymbol_80
  have hw2Impl_2 : (C.S y').w d' 2 < 1 := hSymbol_74 ▸ hSymbol_83
  have hSymbol_13 : Θ ≤ (C.S y).w d 2 := hSymbol_66 ▸ h2
  have h1Impl := h1
  unfold Arithmetic.LevelSeven.One at h1Impl
  rw [e] at h1Impl
  obtain ⟨hL1Impl, -, -, hAnalyticOnNhdEqIsOpenBall⟩ := h1Impl
  have hl : (C.S y).w d (lam D u) ≠ 0 := fun h0 => hL (by rw [← hL1Impl, h0])
  have hnn := placeMaxPrimrecSucc_2.arithmeticStrictBound_2 arithmeticLevelSeven_35 ((C.S y).w d) ((C.S y).δ d) Θ hw2Impl hSymbol_13 hl hP hc hAnalyticOnNhdEqIsOpenBall
  have hPermIdentity : u 0 + u 1 = -(u 2 + u 3) := by
    have := arithmeticLevelSeven_35.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have h31 : (C.S y).w d (u 3) ≤ (C.S y).w d (u 1) := (iffLeSupMemUniv _ u 1).mp hP 3
  have hN : Arithmetic.LevelSeven.CondSuccCondition D ((C.S y).w d) u :=
    ⟨hnn, by rw [hPermIdentity, Valuation.map_neg]; exact lt_of_lt_of_le hc h31,
      by rw [hPermIdentity, Valuation.map_neg]; exact hc⟩
  have hN' : Arithmetic.LevelSeven.CondSuccCondition D ((C.S y').w d') u := placeMaxPrimrecSucc_2.arithmeticLevelSeven_24 hT arithmeticLevelSeven_35 hN
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with hCEqAdd
  have hac : existsFrameFlat u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [existsFrameFlat, hCEqAdd, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [hCEqAdd, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hDirGtIdentity_3 := placeMaxPrimrecSucc_2.dirGt hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y d 1
  have hDirGtIdentity := placeMaxPrimrecSucc_2.dirGt hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y d c
  have hDirGtIdentity_2 := placeMaxPrimrecSucc_2.dirGt hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y' d' 1
  have hDirGtIdentity_4 := placeMaxPrimrecSucc_2.dirGt hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y' d' c
  rw [← hac] at hDirGtIdentity hDirGtIdentity_4
  simp only [Perm.coe_one, Function.comp_id] at hDirGtIdentity_3 hDirGtIdentity_2
  have hJImpl := placeMaxPrimrecSucc_2.placeMaxSubmonoidEnd hG K F D u arithmeticLevelSeven_35 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
    hw2Impl ((C.S y).ap d) (C.frob y d) hDirGtIdentity_3 hDirGtIdentity hN
  have hJ' := placeMaxPrimrecSucc_2.placeMaxSubmonoidEnd hG K F D u arithmeticLevelSeven_35 ((C.S y').w d') ((C.S y').δ d')
    (C.q y' d') hw2Impl_2 ((C.S y').ap d') (C.frob y' d') hDirGtIdentity_2 hDirGtIdentity_4 hN'
  rw [← hLe_2] at hJ'
  have matrixMemO : IsHomogeneousSubalgebraCondition 2 ((C.S y').w d') ((C.S y).δ d) := by rw [hLe_2]; exact (C.S y').ap d'
  rw [← hLe_2, hac]
  refine univImage_29 c hT arithmeticLevelSeven_35 memComplSingletonIff ((C.S y).ap d) matrixMemO hPrimrecSuccEqZero_11 (fun hPc hh => ?_)
    (by rw [← hac]; exact hAnalyticOnNhdEqIsOpenBall)
  obtain ⟨-, -, -, -, ofNatCond_2⟩ := hh hPc
  simp only [Function.comp_apply, hc0, hc1, hc3, ← hac] at ofNatCond_2 ⊢
  rw [if_pos hc] at ofNatCond_2
  have hb : ∀ i, u i ≠ 0 := arithmeticLevelSeven_35.ne
  have subringDepGt : ∀ i, u i = 0 ∨ u i ∈ univImage 1 (arithmeticLevelSeven_21 D ((C.S y).δ d) (C.q y d) u) := fun i =>
    xEqUnivImage_2 (arithmeticMembership_5 D _ u i 0 0).2.1
  have hUnivImageIdentity_2 : nonnegativeMaxNonnegative D ((C.S y).δ d) u = 0 ∨
      nonnegativeMaxNonnegative D ((C.S y).δ d) u ∈ univImage 1 (arithmeticLevelSeven_21 D ((C.S y).δ d) (C.q y d) u) :=
    xEqUnivImage_2 (arithmeticMembership_5 D _ u 0 0 0).2.2.2.2.2
  have subringInProof_37 : lam D u = 0 ∨ lam D u ∈ univImage 1 (arithmeticLevelSeven_21 D ((C.S y).δ d) (C.q y d) u) :=
    xEqUnivImage_2 (arithmeticMembership_5 D _ u 1 3 0).2.2.2.1
  have hValuationIdentity_7 := (placeMaxPrimrecSucc_2.lamIff_4 D _ _ hb Θ hJImpl).mp ofNatCond_2
  refine ⟨(u 1 * nonnegativeMaxNonnegative D ((C.S y).δ d) u / lam D u) ^ 2 / (u 1 / u 3), univImageIdentity_4
    (powEqUnivImage (univImageIdentity_4 (mulEqUnivImage (subringDepGt 1) hUnivImageIdentity_2) subringInProof_37) 2)
    (univImageIdentity_4 (subringDepGt 1) (subringDepGt 3)), fun h0 => hΘ (by rw [← hValuationIdentity_7, h0, map_zero]), hValuationIdentity_7,
    fun hX' => ?_⟩
  have hc' : (C.S y').w d' (u 2 + u 3) < (C.S y').w d' (u 3) := by
    have := hN'.2.2; rwa [hPermIdentity, Valuation.map_neg] at this
  rw [if_pos hc']
  exact (placeMaxPrimrecSucc_2.lamIff_4 D _ _ hb Θ hJ').mpr hX'

theorem placeMaxPrimrecSucc_2 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → primrecSucc L = 0 → Θ ≠ 0 → primrecSucc Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).finsuppStrictBound 2 → Θ ≤ (C.S y').finsuppStrictBound 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → One D ((C.S y').w d') ((C.S y').δ d') u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d y' d' hE h2 h2' h1
  obtain ⟨hδ, -, len, -, hTe⟩ := C.edge _ _ hE
  have hT : PrimrecSuccLenCondition ((C.S y).w d) ((C.S y').w d')
      (univImageUniv D ((C.S y).δ d) (C.q y d) u) len := hTe
  have hLe_2 : (C.S y).δ d = (C.S y').δ d' := hδ
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have matrixMemO : IsHomogeneousSubalgebraCondition 2 ((C.S y').w d') ((C.S y).δ d) := by rw [hLe_2]; exact (C.S y').ap d'
  rw [← hLe_2]
  refine oneInProof_5 hT arithmeticLevelSeven_35 memComplSingletonIff ((C.S y).ap d) matrixMemO hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 (fun e hP hc => ?_) h1
  rw [hLe_2]
  exact addStrictBound_22 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx L Θ hL hIcoMembership_2 hΘ hPrimrecSuccEqZero_11 y d y' d' hE
    h2 h2' h1 e hP hc

theorem aMemUnivImage {F : Type} [Field F] (N : ℕ) (hN : 1 ≤ N) (a : F) (l : List F) :
    a ∈ univImage N (a :: l) := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp <;> exact_mod_cast hN
  · rw [Finset.prod_eq_single (⟨0, by simp⟩ : Fin (a :: l).length)]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem unfoldArithmeticMem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : (2 : F) ∈ univImageUniv D δ q u := by
  unfold univImageUniv Arithmetic.LevelSeven.rangeEqTop
  rw [List.cons_append]
  exact aMemUnivImage 400 (by norm_num) 2 _

theorem aEqB_117 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : logLeNatAbs a = logLeNatAbs b)
    (ho : primrecSucc a = primrecSucc b) : a = b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have h1 : (ofLex (Multiplicative.toAdd a')).1 = (ofLex (Multiplicative.toAdd b')).1 := by
    simpa [logLeNatAbs] using hl
  have h2 : (ofLex (Multiplicative.toAdd a')).2 = (ofLex (Multiplicative.toAdd b')).2 := by
    simpa [primrecSucc] using ho
  have h3 : a' = b' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext h1 h2
  rw [h3]

theorem algebraMapMapOfNatEq {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) {B : Set F} (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (x y : C.V) :
    (C.S x).finsuppStrictBound 2 = (C.S y).finsuppStrictBound 2 := by
  have h2K : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have h2 : (2 : F) ≠ 0 := by
    rw [h2K]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have subgroupZMod_3 : ∀ (z : C.V) d, primrecSucc ((C.S z).w d 2) = 0 := fun z d => by
    rw [h2K]
    exact (C.S z).const d 2
  have hlg : ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound 2) = logLeNatAbs ((C.S C.root).finsuppStrictBound 2) := by
    intro z
    induction C.conn z with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨e, e', he⟩ := hst
      obtain ⟨_, _, len, _, hT⟩ := C.edge _ _ he
      have hE := (hT 2 (unfoldArithmeticMem D _ _ u)).2.1
      simp only [subgroupZMod_3, Int.cast_zero, mul_zero, sub_zero] at hE
      rw [← ih, ← (C.S _).size e' 2, hE, (C.S _).size e 2]
  apply aEqB_117 _ _ ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
  · rw [hlg x, hlg y]
  · rw [(C.S x).hPrimrecSuccEqZero 2, (C.S y).hPrimrecSuccEqZero 2]


theorem subringIdentityIdentity_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem maxBound_92 {c α β x y t z : Γ} (hc : c < 1) (hα : α ≤ c) (hβ : β ≤ c)
    (ht : t ≤ max x y) (hz : z ≤ max (α * x) (β * y)) :
    max (α * β * t ^ 7) (z ^ 7) ≤ c * max (α * x ^ 7) (β * y ^ 7) := by
  have hc6Impl : c ^ 6 ≤ c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hc.le 5)
  apply max_le
  · rcases le_total y x with h | h
    · rw [max_eq_left h] at ht
      calc α * β * t ^ 7 ≤ α * c * x ^ 7 :=
            mul_le_mul' (mul_le_mul_right hβ α) (pow_le_pow_left' ht 7)
        _ = c * (α * x ^ 7) := by rw [mul_comm α c, mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at ht
      calc α * β * t ^ 7 ≤ c * β * y ^ 7 :=
            mul_le_mul' (mul_le_mul_left hα β) (pow_le_pow_left' ht 7)
        _ = c * (β * y ^ 7) := by rw [mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c
  · rcases le_total (β * y) (α * x) with h | h
    · rw [max_eq_left h] at hz
      calc z ^ 7 ≤ (α * x) ^ 7 := pow_le_pow_left' hz 7
        _ = α ^ 6 * (α * x ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (α * x ^ 7) := mul_le_mul_left (pow_le_pow_left' hα 6) _
        _ ≤ c * (α * x ^ 7) := mul_le_mul_left hc6Impl _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at hz
      calc z ^ 7 ≤ (β * y) ^ 7 := pow_le_pow_left' hz 7
        _ = β ^ 6 * (β * y ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (β * y ^ 7) := mul_le_mul_left (pow_le_pow_left' hβ 6) _
        _ ≤ c * (β * y ^ 7) := mul_le_mul_left hc6Impl _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c

theorem arithmeticStrictBound_18 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ) (h2 : w 2 < 1)
    (hs : max (w (u 0)) (w (u 1)) ≤ w 2 * maxCoordinateValuation w u) : Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  have ha0 := hu.ne 0
  have ha1Impl := hu.ne 1
  have ha2Impl := hu.ne 2
  have ha3Impl := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpos : 0 < maxCoordinateValuation w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 ha0) (hle 0)
  have h0 : w (u 0) ≤ w 2 * maxCoordinateValuation w u := le_trans (le_max_left _ _) hs
  have h1 : w (u 1) ≤ w 2 * maxCoordinateValuation w u := le_trans (le_max_right _ _) hs
  have hcnImpl : w 2 * maxCoordinateValuation w u < maxCoordinateValuation w u := mul_lt_of_lt_one_left hpos h2
  have h01Impl : w (u 0 + u 1) < maxCoordinateValuation w u := lt_of_le_of_lt (le_trans (w.map_add _ _) hs) hcnImpl
  have h23 : w (u 2 + u 3) < maxCoordinateValuation w u := by
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [this, Valuation.map_neg]
    exact h01Impl
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (u i))
  have hi' : maxCoordinateValuation w u = w (u i) := hi
  have hNonnegativeEqLeMaxRight_2 : w (u 2) = maxCoordinateValuation w u ∧ w (u 3) = maxCoordinateValuation w u := by
    fin_cases i
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h0) hcnImpl) (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h1) hcnImpl) (lt_irrefl _)
    · have a : w (u 2) = maxCoordinateValuation w u := hi'.symm
      refine ⟨a, le_antisymm (hle 3) ?_⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_left (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
    · have a : w (u 3) = maxCoordinateValuation w u := hi'.symm
      refine ⟨le_antisymm (hle 2) ?_, a⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_right (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
  obtain ⟨hw2Impl, hPowIdentity_11⟩ := hNonnegativeEqLeMaxRight_2
  have hα : w (u 0 / u 3) ≤ w 2 := by
    rw [map_div₀, hPowIdentity_11, div_le_iff₀ hpos]
    exact h0
  have hβ : w (u 1 / u 3) ≤ w 2 := by
    rw [map_div₀, hPowIdentity_11, div_le_iff₀ hpos]
    exact h1
  have hMapDivIdentity_3 : w (u 2 / u 3) = 1 := by rw [map_div₀, hw2Impl, hPowIdentity_11, div_self hpos.ne']
  have hMapDivIdentity_9 : w (u 3 / u 2) = 1 := by rw [map_div₀, hw2Impl, hPowIdentity_11, div_self hpos.ne']
  have hSubringIdentityEqLam_2 : subringIdentity D (u 0 / u 1) = subringIdentity D (u 0 / u 3) - subringIdentity D (u 1 / u 3) := by
    rw [subringIdentityIdentity_110 D ha0 ha1Impl, subringIdentityIdentity_110 D ha0 ha3Impl,
      subringIdentityIdentity_110 D ha1Impl ha3Impl]
    ring
  have hSubringIdentityEqLam_3 : subringIdentity D (u 2 / u 3) =
      -((u 0 / u 3) * subringIdentity D (u 0 / u 3) + (u 1 / u 3) * subringIdentity D (u 1 / u 3)) * (u 3 / u 2) := by
    rw [subringIdentityIdentity_110 D ha2Impl ha3Impl, subringIdentityIdentity_110 D ha0 ha3Impl,
      subringIdentityIdentity_110 D ha1Impl ha3Impl]
    unfold subringIdentity
    have key : (D (u 2) / u 2 - D (u 3) / u 3) - (-((u 0 / u 3) * (D (u 0) / u 0 - D (u 3) / u 3) +
        (u 1 / u 3) * (D (u 1) / u 1 - D (u 3) / u 3)) * (u 3 / u 2)) =
        (D (u 0) + D (u 1) + D (u 2) + D (u 3)) / u 2 -
          D (u 3) * (u 0 + u 1 + u 2 + u 3) / (u 2 * u 3) := by
      field_simp
      ring
    rw [hD, hsum, zero_div, mul_zero, zero_div, sub_zero, sub_eq_zero] at key
    exact key
  have ht : w (subringIdentity D (u 0 / u 1)) ≤ max (w (subringIdentity D (u 0 / u 3))) (w (subringIdentity D (u 1 / u 3))) := by
    rw [hSubringIdentityEqLam_2]
    exact w.map_sub _ _
  have hz : w (subringIdentity D (u 2 / u 3)) ≤ max (w (u 0 / u 3) * w (subringIdentity D (u 0 / u 3)))
      (w (u 1 / u 3) * w (subringIdentity D (u 1 / u 3))) := by
    rw [hSubringIdentityEqLam_3, map_mul, hMapDivIdentity_9, mul_one, Valuation.map_neg]
    have := w.map_add (u 0 / u 3 * subringIdentity D (u 0 / u 3)) (u 1 / u 3 * subringIdentity D (u 1 / u 3))
    rwa [map_mul, map_mul] at this
  have hb := maxBound_92 h2 hα hβ ht hz
  have hPermIdentity : pp D w u 0 1 = w (u 0 / u 3 * (u 1 / u 3) * subringIdentity D (u 0 / u 1) ^ 7) := by
    unfold pp
    rw [← hPowIdentity_11, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    ring
  have epsInProof_12 : pp D w u 2 3 = w (u 2 / u 3 * subringIdentity D (u 2 / u 3) ^ 7) := by
    unfold pp
    rw [← hPowIdentity_11, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have hMulIdentity_32 : pp D w u 0 3 = w (u 0 / u 3 * subringIdentity D (u 0 / u 3) ^ 7) := by
    unfold pp
    rw [← hPowIdentity_11, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have hAddEqValuation : pp D w u 1 3 = w (u 1 / u 3 * subringIdentity D (u 1 / u 3) ^ 7) := by
    unfold pp
    rw [← hPowIdentity_11, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  rw [map_mul, map_mul, map_pow] at hPermIdentity
  rw [map_mul, map_pow, hMapDivIdentity_3, one_mul] at epsInProof_12
  rw [map_mul, map_pow] at hMulIdentity_32 hAddEqValuation
  have hM : 0 < max (w (u 0 / u 3) * w (subringIdentity D (u 0 / u 3)) ^ 7)
      (w (u 1 / u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7) := by
    rcases hu.atTopAlgebraMap with ⟨j, k, hjk⟩
    by_contra hle0
    push Not at hle0
    have hg0 : subringIdentity D (u 0 / u 3) = 0 := by
      have h := le_antisymm ((le_max_left _ _).trans hle0) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left ha3Impl)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left ha0
    have hg1 : subringIdentity D (u 1 / u 3) = 0 := by
      have h := le_antisymm ((le_max_right _ _).trans hle0) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left ha3Impl)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left ha1Impl
    have hg2 : subringIdentity D (u 2 / u 3) = 0 := by rw [hSubringIdentityEqLam_3, hg0, hg1]; ring
    have he : ∀ m, subringIdentity D (u m) = subringIdentity D (u 3) := by
      intro m
      fin_cases m
      · rw [subringIdentityIdentity_110 D ha0 ha3Impl, sub_eq_zero] at hg0; exact hg0
      · rw [subringIdentityIdentity_110 D ha1Impl ha3Impl, sub_eq_zero] at hg1; exact hg1
      · rw [subringIdentityIdentity_110 D ha2Impl ha3Impl, sub_eq_zero] at hg2; exact hg2
      · rfl
    have hq : u j / u k ≠ 0 := div_ne_zero (hu.ne j) (hu.ne k)
    have : D (u j / u k) = subringIdentity D (u j / u k) * (u j / u k) := (div_mul_cancel₀ _ hq).symm
    rw [subringIdentityIdentity_110 D (hu.ne j) (hu.ne k), he j, he k, sub_self, zero_mul] at this
    exact hjk this
  show max (pp D w u 0 1) (pp D w u 2 3) <
    Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have hep : max (pp D w u 0 3) (pp D w u 1 3) ≤
      Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2 :=
    max_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
  rw [hMulIdentity_32, hAddEqValuation] at hep
  rw [hPermIdentity, epsInProof_12]
  exact lt_of_le_of_lt hb (lt_of_lt_of_le (mul_lt_of_lt_one_left hM h2) hep)

def PermArithmeticCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (L Θ : Γ) : Prop :=
  w 2 < 1 ∧ IsHomogeneousSubalgebraCondition 2 w δ ∧ BoundMaxOfFnData w δ q ∧ SubmoduleCondition D w δ q u ∧
  (∀ (σ : Perm (Fin 4)) E, GamEquivCondition D w δ q (u ∘ σ) E → isUnitIffEval w (u ∘ σ) E ≤ w 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D w δ u) ∧
  Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u ∧ w (lam D (sumIdentityUnfoldEq w u)) = L ∧ L ≠ 0 ∧ primrecSucc L = 0 ∧
  Arithmetic.LevelSeven.dEqAdd D w δ u = Θ ^ 28 * L ^ 98 ∧ Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ Θ < 1

theorem existsMemEqSupUniv_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ) (d : Fin 4)
    (h : ∀ b, b ≠ d → w (u b) < maxCoordinateValuation w u) : False := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : maxCoordinateValuation w u = w (u m) := hm
  have inlInr : maxCoordinateValuation w u ≠ 0 := by rw [hN]; exact (Valuation.ne_zero_iff w).2 (hu.ne m)
  have hd : w (u d) < maxCoordinateValuation w u := by
    have hs := Finset.add_sum_erase Finset.univ u (Finset.mem_univ d)
    rw [hu.eq] at hs
    have he : u d = -∑ b ∈ Finset.univ.erase d, u b := eq_neg_of_add_eq_zero_left hs
    rw [he, Valuation.map_neg]
    exact Valuation.map_sum_lt w inlInr fun b hb => h b (Finset.ne_of_mem_erase hb)
  by_cases hmdImpl : m = d
  · subst hmdImpl
    rw [hN] at hd
    exact lt_irrefl _ hd
  · have hm' := h m hmdImpl
    rw [hN] at hm'
    exact lt_irrefl _ hm'

theorem ltOfLtOfLeValuationLt {F : Type} [Field F] (w : Valuation F Γ) {v : Fin 4 → F}
    (hvImpl : v 0 ≠ 0) (h : smallerPairValuationRatio w v < 1) :
    (w (v 0) < maxCoordinateValuation w v ∧ w (v 1) < maxCoordinateValuation w v) ∨ (w (v 2) < maxCoordinateValuation w v ∧ w (v 3) < maxCoordinateValuation w v) := by
  have hN : 0 < maxCoordinateValuation w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 hvImpl)
    (placeMaxPrimrecSucc.leSupMemUnivLe_18 w v 0)
  unfold smallerPairValuationRatio at h
  rw [div_lt_one₀ hN, min_lt_iff, max_lt_iff, max_lt_iff] at h
  exact h

theorem valuationMapAddOfDistinctValLt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (w : Valuation F Γ)
    (hT : ¬ CondSuccCondition D w v → smallerPairValuationRatio w v < 1) :
    smallerPairValuationRatio w v < 1 ∨ ∀ a, w (v a) = maxCoordinateValuation w v := by
  by_cases hn : CondSuccCondition D w v
  · obtain ⟨-, h1, h3⟩ := hn
    have hPermIdentity : w (v 0) = w (v 1) := by
      by_contra hNeInProof
      rw [Valuation.map_add_of_distinct_val w hNeInProof] at h1
      exact absurd h1 (not_lt.2 (le_max_right _ _))
    have hs : v 2 + v 3 = -(v 0 + v 1) := by
      have := hvImpl.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    have h3Impl : w (v 2 + v 3) < w (v 3) := by rw [hs, Valuation.map_neg]; exact h3
    have epsInProof_12 : w (v 2) = w (v 3) := by
      by_contra hNeInProof
      rw [Valuation.map_add_of_distinct_val w hNeInProof] at h3Impl
      exact absurd h3Impl (not_lt.2 (le_max_right _ _))
    have hN : 0 < maxCoordinateValuation w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hvImpl.ne 0))
      (placeMaxPrimrecSucc.leSupMemUnivLe_18 w v 0)
    by_cases hb : w (v 1) = maxCoordinateValuation w v ∧ w (v 3) = maxCoordinateValuation w v
    · right
      intro a
      fin_cases a
      · exact hPermIdentity.trans hb.1
      · exact hb.1
      · exact epsInProof_12.trans hb.2
      · exact hb.2
    · left
      unfold smallerPairValuationRatio
      rw [div_lt_one₀ hN, hPermIdentity, epsInProof_12, max_self, max_self, min_lt_iff]
      rcases not_and_or.1 hb with h | h
      · exact Or.inl (lt_of_le_of_ne (placeMaxPrimrecSucc.leSupMemUnivLe_18 w v 1) h)
      · exact Or.inr (lt_of_le_of_ne (placeMaxPrimrecSucc.leSupMemUnivLe_18 w v 3) h)
  · exact Or.inl (hT hn)

theorem maxBound_189 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = maxCoordinateValuation w u) (a b c : Fin 4) :
    pp D w u a c ≤ max (pp D w u a b) (pp D w u b c) := by
  unfold pp
  rw [placeMaxPrimrecSucc.subringIdentityIdentity_143 D (hu a) (hu b) (hu c)]
  simp only [Valuation.map_mul, Valuation.map_pow, hN]
  rcases le_total (w (subringIdentity D (u a / u b))) (w (subringIdentity D (u b / u c))) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have : w (subringIdentity D (u a / u b) + subringIdentity D (u b / u c)) ≤ w (subringIdentity D (u b / u c)) :=
      (Valuation.map_add _ _ _).trans (max_le h le_rfl)
    gcongr
    exact zero_le
  · refine le_trans ?_ (le_max_left _ _)
    have : w (subringIdentity D (u a / u b) + subringIdentity D (u b / u c)) ≤ w (subringIdentity D (u a / u b)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl h)
    gcongr
    exact zero_le

theorem arithmeticLevelSeven_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = maxCoordinateValuation w u)
    (h1 : pp D w u 0 1 < Arithmetic.LevelSeven.maxWronskianRatio D w u) (h2 : pp D w u 0 2 < Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (h3 : pp D w u 0 3 < Arithmetic.LevelSeven.maxWronskianRatio D w u) : False := by
  have h0 : ∀ a, pp D w u 0 a < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    have h00Impl : pp D w u 0 0 < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
      rw [placeMaxPrimrecSucc.valueEqZero_979 D w hu]; exact lt_of_le_of_lt zero_le h1
    intro a
    fin_cases a
    exacts [h00Impl, h1, h2, h3]
  have hlt : ∀ a b, pp D w u a b < Arithmetic.LevelSeven.maxWronskianRatio D w u := fun a b =>
    lt_of_le_of_lt (maxBound_189 D w hu hN a 0 b)
      (max_lt (by rw [placeMaxPrimrecSucc.unfoldSubringIdentityEq_6 D w hu]; exact h0 a) (h0 b))
  have hpos : ⊥ < Arithmetic.LevelSeven.maxWronskianRatio D w u := lt_of_le_of_lt bot_le h1
  have hs : Arithmetic.LevelSeven.maxWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u :=
    (Finset.sup_lt_iff (s := Finset.univ) hpos).2 fun (c : Fin 4 × Fin 4) _ => hlt c.1 c.2
  exact lt_irrefl _ hs

theorem arithmeticLevelSeven_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = maxCoordinateValuation w u) {i j : Fin 3} (hij : i ≠ j)
    (hi : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (hj : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) < Arithmetic.LevelSeven.maxWronskianRatio D w u) : False := by
  have hT : ∀ a b c, pp D w u a b < Arithmetic.LevelSeven.maxWronskianRatio D w u → pp D w u b c < Arithmetic.LevelSeven.maxWronskianRatio D w u →
      pp D w u a c < Arithmetic.LevelSeven.maxWronskianRatio D w u := fun a b c h h' =>
    lt_of_le_of_lt (maxBound_189 D w hu hN a b c) (max_lt h h')
  have hS : ∀ a b, pp D w u a b < Arithmetic.LevelSeven.maxWronskianRatio D w u → pp D w u b a < Arithmetic.LevelSeven.maxWronskianRatio D w u :=
    fun a b h => by rw [placeMaxPrimrecSucc.unfoldSubringIdentityEq_6 D w hu]; exact h
  fin_cases i <;> fin_cases j <;>
    simp [Arithmetic.LevelSeven.pairedWronskianRatio, toFunInvFun, placeMaxPrimrecSucc.unfoldEqInProof_42, swap_apply_def] at hi hj hij
  · exact arithmeticLevelSeven_25 D w hu hN hi.1 hj.1 (hT 0 2 3 hj.1 hi.2)
  · exact arithmeticLevelSeven_25 D w hu hN hi.1 (hT 0 3 2 hj.1 (hS 2 3 hi.2)) hj.1
  · exact arithmeticLevelSeven_25 D w hu hN hj.1 hi.1 (hT 0 2 3 hi.1 hj.2)
  · exact arithmeticLevelSeven_25 D w hu hN (hT 0 2 1 hi.1 hj.2) hi.1 hj.1
  · exact arithmeticLevelSeven_25 D w hu hN hj.1 (hT 0 3 2 hi.1 (hS 2 3 hj.2)) hi.1
  · exact arithmeticLevelSeven_25 D w hu hN (hT 0 2 1 hj.1 hi.2) hj.1 hi.1

theorem hiSwap {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ) {i j : Fin 3}
    (hij : i ≠ j) (hi : smallerPairValuationRatio w (toFunInvFun i u) < 1) (hj : smallerPairValuationRatio w (toFunInvFun j u) < 1) : False := by
  have hi' := ltOfLtOfLeValuationLt w ((placeMaxPrimrecSucc.arithmeticLevelSeven_22 hu (swap 1 i.succ)).ne 0) hi
  have hj' := ltOfLtOfLeValuationLt w ((placeMaxPrimrecSucc.arithmeticLevelSeven_22 hu (swap 1 j.succ)).ne 0) hj
  have key := existsMemEqSupUniv_2 hu w
  rw [placeMaxPrimrecSucc.unfoldLeAntisymmEq_51] at hi' hj'
  fin_cases i <;> fin_cases j <;> simp [swap_apply_def] at hi' hj' hij <;>
    rcases hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj' with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first
    | (refine key 0 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 1 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 2 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 3 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)

theorem iEqJ_18 : placeMax → submonoidEnd_2 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → BoundMaxOfFnData w δ q → SubmoduleCondition D w δ q u → ∀ i j : Fin 3,
    Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) < Arithmetic.LevelSeven.maxWronskianRatio D w u →
    Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) < Arithmetic.LevelSeven.maxWronskianRatio D w u → i = j := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hA hF hL i j hi hj
  by_contra hij
  have hR : ∀ σ : Perm (Fin 4), Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ σ) = Arithmetic.LevelSeven.dEqAdd D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hA hF).2.1
  have key : ∀ k : Fin 3, Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun k u) < Arithmetic.LevelSeven.maxWronskianRatio D w u →
      smallerPairValuationRatio w (toFunInvFun k u) < 1 ∨ ∀ a, w (u a) = maxCoordinateValuation w u := by
    intro k hk
    have hs : Arithmetic.LevelSeven.SubMatrixRelEqCases D (toFunInvFun k u) := placeMaxPrimrecSucc.arithmeticLevelSeven_22 hu (swap 1 k.succ)
    have hep : Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun k u) = Arithmetic.LevelSeven.maxWronskianRatio D w u :=
      placeMaxPrimrecSucc.arithmeticIdentity_60 D w u _
    have ht := hG.1.2.2.2.2.2 K F D (toFunInvFun k u) hs w δ q h2 hA hF
      (placeMaxPrimrecSucc.submoduleCondition_61 hR hL (swap 1 k.succ)) (by rw [hep]; exact hk)
    rcases valuationMapAddOfDistinctValLt hs w (fun hn => (ht.2.1 hn).1) with h | h
    · exact Or.inl h
    · refine Or.inr fun a => ?_
      have e := h (swap 1 k.succ a)
      rw [show maxCoordinateValuation w (toFunInvFun k u) = maxCoordinateValuation w u from placeMaxPrimrecSucc.unfoldLeAntisymmEq_51 w u _] at e
      simpa only [toFunInvFun, Function.comp_apply, swap_apply_self] using e
  rcases key i hi with hsi | hNi
  · rcases key j hj with hsj | algebraicNumbersInr
    · exact hiSwap hu w hij hsi hsj
    · exact arithmeticLevelSeven_13 D w hu.ne algebraicNumbersInr hij hi hj
  · exact arithmeticLevelSeven_13 D w hu.ne hNi hij hi hj

theorem uIdentity_42 {F : Type} (u : Fin 4 → F) : toFunInvFun 0 u = u := by
  funext i
  simp [toFunInvFun]

theorem arithmeticStrictBound_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4)
    (h : Arithmetic.LevelSeven.pp D S.finsuppStrictBound u a.1 a.2 < Arithmetic.LevelSeven.pp D S.finsuppStrictBound u b.1 b.2) :
    Arithmetic.LevelSeven.pp D (S.w d) u a.1 a.2 < Arithmetic.LevelSeven.pp D (S.w d) u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, Arithmetic.LevelSeven.pp D v u a.1 a.2 < Arithmetic.LevelSeven.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * subringIdentity D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * subringIdentity D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold Arithmetic.LevelSeven.pp
    have h0 : 0 < maxCoordinateValuation v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  exact placeMaxPrimrecSucc.absurdNotLtLt S d h

theorem arithmeticStrictBound_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (h : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.LevelSeven.maxWronskianRatio at h ⊢
  rw [placeMaxPrimrecSucc_2.arithmeticIdentity_34, placeMaxPrimrecSucc_2.arithmeticIdentity_34] at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (arithmeticStrictBound_16 S d hu (σ 0, σ 1) c hc.1)
    (arithmeticStrictBound_16 S d hu (σ 2, σ 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem arithmeticStrictBound_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w : Valuation F Γ) (h2 : w 2 < 1) (hs : smallerPairValuationRatio w u ≤ w 2) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  have h0 : 0 < maxCoordinateValuation w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu.ne 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold smallerPairValuationRatio at hs
  rw [div_le_iff₀ h0] at hs
  rcases min_le_iff.mp hs with h | h
  · exact arithmeticStrictBound_18 hu w h2 h
  · have hA : Arithmetic.LevelSeven.SubMatrixRelEqCases D (existsFrameFlat u) := by
      rw [placeMaxPrimrecSucc.swapIdentity_23]
      exact placeMaxPrimrecSucc.arithmeticLevelSeven_17 hu _
    have hm : max (w (existsFrameFlat u 0)) (w (existsFrameFlat u 1)) ≤ w 2 * maxCoordinateValuation w (existsFrameFlat u) := by
      rw [placeMaxPrimrecSucc.maxIdentityMaxCommEq_6]
      exact h
    have := arithmeticStrictBound_18 hA w h2 hm
    rwa [placeMaxPrimrecSucc.arithmeticIdentity_9, placeMaxPrimrecSucc.swapIdentity_23,
      placeMaxPrimrecSucc.arithmeticIdentity_60] at this

theorem arithmeticStrictBound_5 (hG : placeMax) (hQ : PrimCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (isIntegralInProof_181 : PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u) (y : C.V) (d0 : (C.S y).Dir)
    (h0 : Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d0) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d0) u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u := by
  obtain ⟨q0, hq0Impl⟩ := (placeMaxPrimrecSucc.permLeArithmetic hG hQ K F D u hu isIntegralInProof_181 B hB C y).1
  have hlowImpl := ((placeMaxPrimrecSucc.permLeArithmetic hG hQ K F D u hu isIntegralInProof_181 B hB C y).2 q0 hq0Impl).1
  obtain ⟨t, ht, -⟩ := C.levelSeven y
  have hflatImpl : Flat u (C.S y) := ((hQ K F D u hu isIntegralInProof_181 B hB C).1.2 y).1
  have hz : NonnegativeMaxNonnegativeCondition D (C.S y).finsuppStrictBound u := by
    by_contra hn
    have hallImpl : ∀ d, ¬ NonnegativeMaxNonnegativeCondition D ((C.S y).w d) u := by
      by_cases hO : ArithmeticLevelSevenCondition (C.S y).finsuppStrictBound u
      · exact (hG.2.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ hq0Impl (C.frob y) hlowImpl hn
          hO).2 hflatImpl
      · exact ((hG.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ hq0Impl (C.frob y) hlowImpl hn
          hO).2 hflatImpl).1
    exact hallImpl d0 ⟨0, by rw [uIdentity_42]; exact h0⟩
  obtain ⟨j, hj⟩ := hz
  have hjd := arithmeticStrictBound_13 (C.S y) d0 hu.ne (swap 1 j.succ) hj
  have hsmImpl := placeMaxPrimrecSucc.oneStrictBound_85 (C.S y) d0
  have hDir_6 := (placeMaxPrimrecSucc.permGt_2 hG hQ K F D u hu isIntegralInProof_181 B hB C y d0).1
  have hj0 : j = 0 := iEqJ_18 hG K F D u hu ((C.S y).w d0) ((C.S y).δ d0) (C.q y d0) hsmImpl
    ((C.S y).ap d0) (C.frob y d0) hDir_6 j 0 hjd (by rw [uIdentity_42]; exact h0)
  subst hj0
  rw [uIdentity_42] at hj
  refine ⟨hj, fun d => ?_⟩
  have := arithmeticStrictBound_13 (C.S y) d hu.ne 1 (by simpa using hj)
  simpa using this

theorem arithmeticStrictBound_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    {y y' : C.V} {d : (C.S y).Dir} {d' : (C.S y').Dir} (hE : C.Edge ⟨y, d⟩ ⟨y', d'⟩)
    (h : Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) :
    Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y').w d') u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y').w d') u := by
  obtain ⟨-, -, len, -, hTe⟩ := C.edge _ _ hE
  have hT : PrimrecSuccLenCondition ((C.S y).w d) ((C.S y').w d')
      (univImageUniv D ((C.S y).δ d) (C.q y d) u) len := hTe
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.LevelSeven.maxWronskianRatio at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (placeMaxPrimrecSucc_2.arithmeticStrictBound_4 hT hu (0, 1) c hc.1)
    (placeMaxPrimrecSucc_2.arithmeticStrictBound_4 hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D ((C.S y').w d') u c.1 c.2)
      (Finset.mem_univ c))

theorem arithmeticStrictBound_17 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ y,
      Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx y
  obtain ⟨x, d, hxd⟩ := hx
  have hstepImpl : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S a).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S a).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S a).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S a).w e) u) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S b).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S b).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S b).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact arithmeticStrictBound_5 hG hQ arithmeticLevelSeven_35 isIntegralInProof_181 hB C b e' (arithmeticStrictBound_8 arithmeticLevelSeven_35.ne C hE (ha.2 e))
  have hTendstoEqProdMkNhds : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S a).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S a).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S a).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S a).w e) u) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S b).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S b).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S b).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact hstepImpl _ _ hbc ih
  have hback : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx := arithmeticStrictBound_5 hG hQ arithmeticLevelSeven_35 isIntegralInProof_181 hB C x d
    (arithmeticStrictBound_3 arithmeticLevelSeven_35 _ (placeMaxPrimrecSucc.oneStrictBound_85 (C.S x) d) hxd)
  have primeInProof_32 := hTendstoEqProdMkNhds x C.root (hback x (C.conn x)) hPx
  exact hTendstoEqProdMkNhds C.root y (C.conn y) primeInProof_32

theorem subringIdentityIdentity_75 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem subringIdentityIdentity_43 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  have h1 : subringIdentity D (g / h * h) = subringIdentity D (g / h) + subringIdentity D h :=
    subringIdentityIdentity_75 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem subringIdentityIdentity_141 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (subringIdentity D (g / h)) = w (subringIdentity D (h / g)) := by
  rw [subringIdentityIdentity_43 D hg hh, subringIdentityIdentity_43 D hh hg, ← Valuation.map_neg, neg_sub]

theorem subringIdentityLeMax_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : w (subringIdentity D (a / c)) ≤ max (w (subringIdentity D (a / b))) (w (subringIdentity D (b / c))) := by
  have e : subringIdentity D (a / c) = subringIdentity D (a / b) + subringIdentity D (b / c) := by
    rw [subringIdentityIdentity_43 D ha hc, subringIdentityIdentity_43 D ha hb, subringIdentityIdentity_43 D hb hc]; ring
  rw [e]
  exact Valuation.map_add _ _ _

theorem aLeB_32 {a b c : Γ} (hc : c ≠ 0) (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at h'

theorem mulStrictBound_48 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b :=
  lt_of_le_of_ne (by gcongr) fun e =>
    h.ne (aLeB_32 hc e.le |>.antisymm (aLeB_32 hc e.ge))

theorem powStrictBound_96 {a b : Γ} (h : a < b) (n : ℕ) : a ^ (n + 1) < b ^ (n + 1) := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    calc a ^ (n + 1 + 1) = a ^ (n + 1) * a := pow_succ _ _
      _ ≤ b ^ (n + 1) * a := by gcongr
      _ < b ^ (n + 1) * b := mulStrictBound_48 (pow_ne_zero _ hb) h
      _ = b ^ (n + 1 + 1) := (pow_succ _ _).symm

theorem aLeB_28 {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b :=
  not_lt.1 fun hc => not_le.2 (powStrictBound_96 hc 6) h

theorem arithmeticIdentity_50 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : Arithmetic.LevelSeven.pp D w u i j = Arithmetic.LevelSeven.pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  simp only [Valuation.map_mul, Valuation.map_pow, subringIdentityIdentity_141 D w (hu i) (hu j)]
  rw [mul_comm (w (u i)) (w (u j))]

theorem arithmeticEqZero_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i : Fin 4) : Arithmetic.LevelSeven.pp D w u i i = 0 := by
  unfold Arithmetic.LevelSeven.pp subringIdentity
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem arithmeticBound_33 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i j : Fin 4} (h : ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3))) :
    Arithmetic.LevelSeven.pp D w u i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
  rcases h with ⟨hi | hi, hj | hj⟩ | ⟨hi | hi, hj | hj⟩ <;> subst hi hj <;>
    first
    | (rw [arithmeticEqZero_4 D w hu]; exact zero_le)
    | exact le_max_left _ _
    | exact le_max_right _ _
    | (rw [arithmeticIdentity_50 D w hu]; exact le_max_left _ _)
    | (rw [arithmeticIdentity_50 D w hu]; exact le_max_right _ _)

theorem arithmeticBound_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i k i' k' : Fin 4}
    (hi : w (u i) ≤ w (u i')) (hk : w (u k) ≤ w (u k'))
    (ho : w (subringIdentity D (u i / u k)) ≤ w (subringIdentity D (u i' / u k'))) :
    Arithmetic.LevelSeven.pp D w u i k ≤ Arithmetic.LevelSeven.pp D w u i' k' := by
  unfold Arithmetic.LevelSeven.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  gcongr

theorem arithmeticBound_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i j k : Fin 4}
    (h : w (subringIdentity D (u i / u k)) ≤ w (subringIdentity D (u i / u j))) :
    Arithmetic.LevelSeven.pp D w u i k * w (u j) ≤ maxCoordinateValuation w u * Arithmetic.LevelSeven.pp D w u i j := by
  unfold Arithmetic.LevelSeven.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  rw [div_mul_eq_mul_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right ?_ zero_le
  have hk : w (u k) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  calc w (u i) * w (u k) * w (subringIdentity D (u i / u k)) ^ 7 * w (u j)
      = w (u k) * (w (u i) * w (u j) * w (subringIdentity D (u i / u k)) ^ 7) := by ac_rfl
    _ ≤ maxCoordinateValuation w u * (w (u i) * w (u j) * w (subringIdentity D (u i / u j)) ^ 7) := by gcongr

theorem xLtE {x p e s M a : Γ} (h1 : x * a ≤ M * p) (h2 : p < s ^ 2 * e)
    (h3 : s * M ≤ a) (h4 : s ≤ 1) (ha : a ≠ 0) : x < e := by
  by_contra hx
  push Not at hx
  have he : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h2
    exact not_lt.2 zero_le h2
  have hae : a * e ≤ M * p := by
    rw [mul_comm a e]
    exact (by gcongr : e * a ≤ x * a).trans h1
  have hM : M ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hae
    exact mul_ne_zero ha he (le_antisymm hae zero_le)
  have key : M * (s ^ 2 * e) ≤ M * p :=
    calc M * (s ^ 2 * e) = (s * M) * (s * e) := by rw [pow_two]; ac_rfl
      _ ≤ a * (1 * e) := by gcongr
      _ ≤ M * p := by rw [one_mul]; exact hae
  exact not_le.2 h2 (aLeB_32 hM key)

theorem arithmeticStrictBound_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i i0 k mvPolynomialInProof : Fin 4} {s : Γ}
    (hpi : Arithmetic.LevelSeven.pp D w u i i0 < s ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (hpk : Arithmetic.LevelSeven.pp D w u k mvPolynomialInProof < s ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (hia : w (u i) ≤ w (u i0)) (hkbImpl : w (u k) ≤ w (u mvPolynomialInProof))
    (hsa : s * maxCoordinateValuation w u ≤ w (u i0)) (hsbImpl : s * maxCoordinateValuation w u ≤ w (u mvPolynomialInProof)) (hs1 : s ≤ 1) :
    Arithmetic.LevelSeven.pp D w u i k < Arithmetic.LevelSeven.maxWronskianRatio D w u ∨
      Arithmetic.LevelSeven.pp D w u i k ≤ Arithmetic.LevelSeven.pp D w u i0 mvPolynomialInProof := by
  have t1 := subringIdentityLeMax_4 D w (hu i) (hu i0) (hu k)
  have t2 := subringIdentityLeMax_4 D w (hu i0) (hu mvPolynomialInProof) (hu k)
  rcases le_max_iff.1 t1 with h1 | h1
  · exact Or.inl (xLtE (arithmeticBound_24 D w u h1) hpi hsa hs1
      ((Valuation.ne_zero_iff w).2 (hu i0)))
  · rcases le_max_iff.1 (h1.trans t2) with h2 | h2
    · exact Or.inr (arithmeticBound_23 D w u hia hkbImpl h2)
    · left
      rw [arithmeticIdentity_50 D w hu i k]
      have h3 : w (subringIdentity D (u k / u i)) ≤ w (subringIdentity D (u k / u mvPolynomialInProof)) := by
        rw [subringIdentityIdentity_141 D w (hu k) (hu i), subringIdentityIdentity_141 D w (hu k) (hu mvPolynomialInProof)]
        exact h2
      exact xLtE (arithmeticBound_24 D w u h3) hpk hsbImpl hs1
        ((Valuation.ne_zero_iff w).2 (hu mvPolynomialInProof))

theorem subringIdentityLtL {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {j j0Impl : Fin 4} {s L : Γ}
    (hj : w (u j) = w (u j0Impl)) (hc : w (u j0Impl) ≠ 0) (hs : s * maxCoordinateValuation w u ≤ w (u j0Impl)) (hs1 : s ≤ 1)
    (hlt : Arithmetic.LevelSeven.pp D w u j0Impl j < s ^ 2 * (s * L ^ 7)) : w (subringIdentity D (u j0Impl / u j)) < L := by
  by_contra hx
  push Not at hx
  have hM : maxCoordinateValuation w u ≠ 0 := fun h =>
    hc (le_antisymm ((Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j0Impl)).trans
      h.le) zero_le)
  have hpp : s ^ 2 * w (subringIdentity D (u j0Impl / u j)) ^ 7 ≤ Arithmetic.LevelSeven.pp D w u j0Impl j := by
    unfold Arithmetic.LevelSeven.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hj]
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hM))]
    calc s ^ 2 * w (subringIdentity D (u j0Impl / u j)) ^ 7 * maxCoordinateValuation w u ^ 2
        = (s * maxCoordinateValuation w u) * (s * maxCoordinateValuation w u) * w (subringIdentity D (u j0Impl / u j)) ^ 7 := by
          rw [pow_two, pow_two]; ac_rfl
      _ ≤ w (u j0Impl) * w (u j0Impl) * w (subringIdentity D (u j0Impl / u j)) ^ 7 := by gcongr
  have h7 : s ^ 2 * (s * L ^ 7) ≤ s ^ 2 * w (subringIdentity D (u j0Impl / u j)) ^ 7 := by
    gcongr
    calc s * L ^ 7 ≤ 1 * L ^ 7 := by gcongr
      _ = L ^ 7 := one_mul _
      _ ≤ _ := by gcongr
  exact not_le.2 hlt (h7.trans hpp)

theorem maxEqMin_2 (a b L : Γ) :
    a * b * L ^ 7 / max a b ^ 2 = min a b / max a b * L ^ 7 := by
  rcases eq_or_ne (max a b) 0 with hM | hM
  · rw [hM]; simp
  rw [div_eq_iff (pow_ne_zero 2 hM), ← min_mul_max a b]
  calc min a b * max a b * L ^ 7 = (min a b / max a b * max a b) * (max a b * L ^ 7) := by
        rw [div_mul_cancel₀ _ hM]; ac_rfl
    _ = min a b / max a b * L ^ 7 * max a b ^ 2 := by rw [pow_two]; ac_rfl

theorem existsInlLeRfl {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i0 : Fin 4, (i0 = 0 ∨ i0 = 1) ∧ sumIdentityUnfoldEq w u 1 = u i0 ∧ w (u 0) ≤ w (u i0) ∧
      w (u 1) ≤ w (u i0) := by
  by_cases h : w (u 1) < w (u 0)
  · refine ⟨0, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [sumIdentityUnfoldEq, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨1, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [sumIdentityUnfoldEq, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem mvPolynomialIdentity_535 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ mvPolynomialInProof : Fin 4, (mvPolynomialInProof = 2 ∨ mvPolynomialInProof = 3) ∧ sumIdentityUnfoldEq w u 3 = u mvPolynomialInProof ∧ w (u 2) ≤ w (u mvPolynomialInProof) ∧
      w (u 3) ≤ w (u mvPolynomialInProof) := by
  by_cases h : w (u 3) < w (u 2)
  · refine ⟨2, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [sumIdentityUnfoldEq, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨3, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [sumIdentityUnfoldEq, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem subringIdentityEqLam : placeMax → submonoidEnd_2 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → BoundMaxOfFnData w δ q → SubmoduleCondition D w δ q u →
    Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u →
    w (lam D (sumIdentityUnfoldEq w u)) ≠ 0 ∧
    (∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w (u 0) ≤ w (u i) → w (u 1) ≤ w (u i) → w (u 2) ≤ w (u k) → w (u 3) ≤ w (u k) →
      w (subringIdentity D (u i / u k)) = w (lam D (sumIdentityUnfoldEq w u))) ∧
    Arithmetic.LevelSeven.maxWronskianRatio D w u = smallerPairValuationRatio w u * w (lam D (sumIdentityUnfoldEq w u)) ^ 7 ∧
    Arithmetic.LevelSeven.dEqAdd D w δ u ≤ smallerPairValuationRatio w u ^ 28 * w (lam D (sumIdentityUnfoldEq w u)) ^ 98 := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hLamMembership hLinearIndependentGt finrankLog_3 hnn
  obtain ⟨coefficientNormInProof, hT2Impl, coefficientNormMvPolynomial⟩ := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hLamMembership hLinearIndependentGt finrankLog_3 hnn
  have hNeInProof := hu.ne
  obtain ⟨i0, hi0Impl, hs1, hA0Impl, hA1⟩ := existsInlLeRfl w u
  obtain ⟨mvPolynomialInProof, hk0Impl, hEquivIdentity, hB2, frameInProof_3⟩ := mvPolynomialIdentity_535 w u
  have hlam : lam D (sumIdentityUnfoldEq w u) = subringIdentity D (u i0 / u mvPolynomialInProof) := by
    show subringIdentity D (sumIdentityUnfoldEq w u 1 / sumIdentityUnfoldEq w u 3) = _
    rw [hs1, hEquivIdentity]
  rw [hlam]
  have ha0 : w (u i0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNeInProof i0)
  have hb0Impl : w (u mvPolynomialInProof) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNeInProof mvPolynomialInProof)
  have hMaxIdentity_21 : max (w (u 0)) (w (u 1)) = w (u i0) :=
    le_antisymm (max_le hA0Impl hA1) (by rcases hi0Impl with h | h <;> rw [h] <;> simp)
  have hMaxEqMvPolynomial : max (w (u 2)) (w (u 3)) = w (u mvPolynomialInProof) :=
    le_antisymm (max_le hB2 frameInProof_3) (by rcases hk0Impl with h | h <;> rw [h] <;> simp)
  have hM : maxCoordinateValuation w u = max (w (u i0)) (w (u mvPolynomialInProof)) := by
    rw [← hMaxIdentity_21, ← hMaxEqMvPolynomial]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp
    · have h : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
        Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
      exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  have hNeIdentity : maxCoordinateValuation w u ≠ 0 := by
    rw [hM]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hscImpl : smallerPairValuationRatio w u = min (w (u i0)) (w (u mvPolynomialInProof)) / maxCoordinateValuation w u := by
    unfold smallerPairValuationRatio; rw [hMaxIdentity_21, hMaxEqMvPolynomial]
  have hMinpolyDistinct : min (w (u i0)) (w (u mvPolynomialInProof)) ≠ 0 := by
    rcases min_choice (w (u i0)) (w (u mvPolynomialInProof)) with h | h <;> rw [h] <;> assumption
  have hsa : smallerPairValuationRatio w u * maxCoordinateValuation w u ≤ w (u i0) := by
    rw [hscImpl, div_mul_cancel₀ _ hNeIdentity]; exact min_le_left _ _
  have hsbImpl : smallerPairValuationRatio w u * maxCoordinateValuation w u ≤ w (u mvPolynomialInProof) := by
    rw [hscImpl, div_mul_cancel₀ _ hNeIdentity]; exact min_le_right _ _
  have hslImpl : smallerPairValuationRatio w u ≤ 1 := by
    rw [hscImpl, div_le_iff₀ (zero_lt_iff.2 hNeIdentity), one_mul, hM]; exact min_le_max
  have hsne : smallerPairValuationRatio w u ≠ 0 := by rw [hscImpl]; exact div_ne_zero hMinpolyDistinct hNeIdentity
  have hMvPolynomialIdentity_142 : ∀ i k, w (u i) = w (u i0) → w (u k) = w (u mvPolynomialInProof) →
      Arithmetic.LevelSeven.pp D w u i k = smallerPairValuationRatio w u * w (subringIdentity D (u i / u k)) ^ 7 := by
    intro i k hi hk
    unfold Arithmetic.LevelSeven.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hi, hk]
    rw [hscImpl, hM]
    exact maxEqMin_2 _ _ _
  have hMvPolynomialIdentity_9 : ∀ i, (i = 0 ∨ i = 1) → w (u i) ≤ w (u i0) := by
    rintro i (h | h) <;> rw [h] <;> assumption
  have hMatrixIdentity_3 : ∀ k, (k = 2 ∨ k = 3) → w (u k) ≤ w (u mvPolynomialInProof) := by
    rintro k (h | h) <;> rw [h] <;> assumption
  have hcrImpl : ∀ i k, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      Arithmetic.LevelSeven.pp D w u i k < Arithmetic.LevelSeven.maxWronskianRatio D w u ∨
        Arithmetic.LevelSeven.pp D w u i k ≤ Arithmetic.LevelSeven.pp D w u i0 mvPolynomialInProof := fun i k hi hk =>
    arithmeticStrictBound_9 D w hNeInProof
      (lt_of_le_of_lt (arithmeticBound_33 D w hNeInProof (Or.inl ⟨hi, hi0Impl⟩)) coefficientNormInProof)
      (lt_of_le_of_lt (arithmeticBound_33 D w hNeInProof (Or.inr ⟨hk, hk0Impl⟩)) coefficientNormInProof)
      (hMvPolynomialIdentity_9 i hi) (hMatrixIdentity_3 k hk) hsa hsbImpl hslImpl
  have pairInProof_27 : ∀ j : Fin 4, (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by decide
  have hallImpl : ∀ c : Fin 4 × Fin 4, Arithmetic.LevelSeven.pp D w u c.1 c.2 < Arithmetic.LevelSeven.maxWronskianRatio D w u ∨
      Arithmetic.LevelSeven.pp D w u c.1 c.2 ≤ Arithmetic.LevelSeven.pp D w u i0 mvPolynomialInProof := by
    rintro ⟨i, k⟩
    rcases pairInProof_27 i with hi | hi <;> rcases pairInProof_27 k with hk | hk
    · exact Or.inl (lt_of_le_of_lt (arithmeticBound_33 D w hNeInProof (Or.inl ⟨hi, hk⟩)) hnn)
    · exact hcrImpl i k hi hk
    · rw [arithmeticIdentity_50 D w hNeInProof]; exact hcrImpl k i hk hi
    · exact Or.inl (lt_of_le_of_lt (arithmeticBound_33 D w hNeInProof (Or.inr ⟨hi, hk⟩)) hnn)
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D w u = Arithmetic.LevelSeven.pp D w u i0 mvPolynomialInProof := by
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
      have hc' : Arithmetic.LevelSeven.maxWronskianRatio D w u = Arithmetic.LevelSeven.pp D w u c.1 c.2 := hc
      rcases hallImpl c with h | h
      · rw [hc'] at h; exact absurd h (lt_irrefl _)
      · rw [hc']; exact h
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (i0, mvPolynomialInProof))
  have valuationEp : Arithmetic.LevelSeven.maxWronskianRatio D w u = smallerPairValuationRatio w u * w (subringIdentity D (u i0 / u mvPolynomialInProof)) ^ 7 := by
    rw [hep]; exact hMvPolynomialIdentity_142 i0 mvPolynomialInProof rfl rfl
  have hL : w (subringIdentity D (u i0 / u mvPolynomialInProof)) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero] at valuationEp
    rw [valuationEp] at hnn
    exact not_lt.2 zero_le hnn
  refine ⟨hL, ?_, valuationEp, ?_⟩
  · intro i k hi hk h0 h1 h2' h3Impl
    have hia : w (u i) = w (u i0) :=
      le_antisymm (hMvPolynomialIdentity_9 i hi) (by rcases hi0Impl with h | h <;> rw [h] <;> assumption)
    have hkbImpl : w (u k) = w (u mvPolynomialInProof) :=
      le_antisymm (hMatrixIdentity_3 k hk) (by rcases hk0Impl with h | h <;> rw [h] <;> assumption)
    apply le_antisymm
    · apply aLeB_28
      apply aLeB_32 hsne
      rw [← hMvPolynomialIdentity_142 i k hia hkbImpl, ← valuationEp]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (i, k))
    · have hx : w (subringIdentity D (u i0 / u i)) < w (subringIdentity D (u i0 / u mvPolynomialInProof)) := by
        apply subringIdentityLtL D w u hia ha0 hsa hslImpl
        rw [← valuationEp]
        exact lt_of_le_of_lt (arithmeticBound_33 D w hNeInProof (Or.inl ⟨hi0Impl, hi⟩)) coefficientNormInProof
      have hy : w (subringIdentity D (u mvPolynomialInProof / u k)) < w (subringIdentity D (u i0 / u mvPolynomialInProof)) := by
        apply subringIdentityLtL D w u hkbImpl hb0Impl hsbImpl hslImpl
        rw [← valuationEp]
        exact lt_of_le_of_lt (arithmeticBound_33 D w hNeInProof (Or.inr ⟨hk0Impl, hk⟩)) coefficientNormInProof
      have t1 := subringIdentityLeMax_4 D w (hNeInProof i0) (hNeInProof i) (hNeInProof mvPolynomialInProof)
      have t2 := subringIdentityLeMax_4 D w (hNeInProof i) (hNeInProof k) (hNeInProof mvPolynomialInProof)
      rw [subringIdentityIdentity_141 D w (hNeInProof k) (hNeInProof mvPolynomialInProof)] at t2
      rcases le_max_iff.1 t1 with h | h
      · exact absurd hx (not_lt.2 h)
      · rcases le_max_iff.1 (h.trans t2) with h' | h'
        · exact h'
        · exact absurd hy (not_lt.2 h')
  · have hR : Arithmetic.LevelSeven.dEqAdd D w δ u ≤ (smallerPairValuationRatio w u * Arithmetic.LevelSeven.maxWronskianRatio D w u) ^ 14 := by
      by_cases hN : Arithmetic.LevelSeven.CondSuccCondition D w u
      · obtain ⟨hR, hjs, -, -⟩ := coefficientNormMvPolynomial hN
        rw [hR]
        calc (smallerPairValuationRatio w u * Arithmetic.LevelSeven.maxWronskianRatio D w u) ^ 6 * Arithmetic.LevelSeven.maxNonnegative D w δ u ^ 8
            ≤ (smallerPairValuationRatio w u * Arithmetic.LevelSeven.maxWronskianRatio D w u) ^ 6 * (smallerPairValuationRatio w u * Arithmetic.LevelSeven.maxWronskianRatio D w u) ^ 8 := by
              gcongr
          _ = (smallerPairValuationRatio w u * Arithmetic.LevelSeven.maxWronskianRatio D w u) ^ 14 := by rw [← pow_add]
      · exact ((hT2Impl hN).2).le
    rw [valuationEp] at hR
    refine hR.trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_two, mul_pow, ← pow_mul, ← pow_mul]

theorem subringIdentityLtL_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} {s N L : Γ}
    (hab : w a = w b) (hs1 : s ≤ 1) (hsbImpl : s ≤ w b / N)
    (h : w (a * b * subringIdentity D (a / b) ^ 7) / N ^ 2 < s ^ 2 * (s * L ^ 7)) :
    w (subringIdentity D (a / b)) < L := by
  by_contra hc
  push Not at hc
  have e : w (a * b * subringIdentity D (a / b) ^ 7) / N ^ 2 = (w b / N) ^ 2 * w (subringIdentity D (a / b)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hab]
    simp only [div_eq_mul_inv, pow_two, mul_inv]
    ac_rfl
  have h1 : s ^ 2 * (s * L ^ 7) ≤ (w b / N) ^ 2 * L ^ 7 :=
    mul_le_mul' (pow_le_pow_left' hsbImpl 2) (mul_le_of_le_one_left' hs1)
  have h2 : (w b / N) ^ 2 * L ^ 7 ≤ (w b / N) ^ 2 * w (subringIdentity D (a / b)) ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' hc 7) _
  rw [e] at h
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

theorem subringIdentityLtX {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : Γ} (hX : X ≠ 0) (ht : S.finsuppStrictBound a = S.finsuppStrictBound b → S.finsuppStrictBound (subringIdentity D (a / b)) < X) :
    S.finsuppStrictBound (subringIdentity D ((if S.finsuppStrictBound b < S.finsuppStrictBound a then a else b) /
      (if S.w d b < S.w d a then a else b))) < X := by
  have h0 : (0 : Γ) < X := zero_lt_iff.2 hX
  have hself : ∀ g : F, g ≠ 0 → S.finsuppStrictBound (subringIdentity D (g / g)) < X := by
    intro g hg
    rw [div_self hg]
    simp [subringIdentity, h0]
  by_cases h1 : S.finsuppStrictBound b < S.finsuppStrictBound a
  · rw [if_pos h1, if_pos (placeMaxPrimrecSucc.valuationMapZeroLt S d h1)]
    exact hself a ha
  · rw [if_neg h1]
    by_cases h2 : S.w d b < S.w d a
    · rw [if_pos h2]
      have hab : S.finsuppStrictBound a = S.finsuppStrictBound b :=
        le_antisymm (not_lt.1 h1) (valuationMapZeroLe S d h2.le)
      have e : subringIdentity D (b / a) = -subringIdentity D (a / b) := by
        rw [placeMaxPrimrecSucc.subringIdentityIdentity_217 hb ha, placeMaxPrimrecSucc.subringIdentityIdentity_217 ha hb]
        ring
      rw [e, Valuation.map_neg]
      exact ht hab
    · rw [if_neg h2]
      exact hself b hb


theorem maxBound_63 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (h0 : u 0 ≠ 0) :
    smallerPairValuationRatio w u ≤ 1 ∧ smallerPairValuationRatio w u ≤ max (w (u 0)) (w (u 1)) / maxCoordinateValuation w u ∧
      smallerPairValuationRatio w u ≤ max (w (u 2)) (w (u 3)) / maxCoordinateValuation w u := by
  have hN : maxCoordinateValuation w u ≠ 0 := by
    intro hN
    have h := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    change w (u 0) ≤ maxCoordinateValuation w u at h
    rw [hN] at h
    exact (Valuation.ne_zero_iff _).2 h0 (le_antisymm h zero_le)
  have h1 : smallerPairValuationRatio w u ≤ max (w (u 0)) (w (u 1)) / maxCoordinateValuation w u :=
    placeMaxPrimrecSucc.divEqInvMulMulLeMulRightLe _ (min_le_left _ _)
  refine ⟨h1.trans ?_, h1, placeMaxPrimrecSucc.divEqInvMulMulLeMulRightLe _ (min_le_right _ _)⟩
  calc max (w (u 0)) (w (u 1)) / maxCoordinateValuation w u ≤ maxCoordinateValuation w u / maxCoordinateValuation w u := by
        apply placeMaxPrimrecSucc.divEqInvMulMulLeMulRightLe
        rw [placeMaxPrimrecSucc.maxIdentity_261]
        exact le_max_left _ _
    _ = 1 := div_self hN

theorem lamIdentity_74 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0)
    (hL : S.finsuppStrictBound (lam D (sumIdentityUnfoldEq S.finsuppStrictBound u)) ≠ 0)
    (h01Impl : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) → S.finsuppStrictBound (subringIdentity D (u 0 / u 1)) < S.finsuppStrictBound (lam D (sumIdentityUnfoldEq S.finsuppStrictBound u)))
    (h23 : S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) → S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) < S.finsuppStrictBound (lam D (sumIdentityUnfoldEq S.finsuppStrictBound u))) :
    S.w d (lam D (sumIdentityUnfoldEq S.finsuppStrictBound u)) = S.w d (lam D (sumIdentityUnfoldEq (S.w d) u)) := by
  obtain ⟨-, a1, -, a3⟩ := placeMaxPrimrecSucc.unfoldSwapApplyOfNeOfNeLt S.finsuppStrictBound u
  obtain ⟨-, b1Impl, -, b3Impl⟩ := placeMaxPrimrecSucc.unfoldSwapApplyOfNeOfNeLt (S.w d) u
  have s1 := subringIdentityLtX S d (hNeInProof 0) (hNeInProof 1) hL h01Impl
  have s3Impl := subringIdentityLtX S d (hNeInProof 2) (hNeInProof 3) hL h23
  rw [← a1, ← b1Impl] at s1
  rw [← a3, ← b3Impl] at s3Impl
  have nz := placeMaxPrimrecSucc.valueNeZero_368 S.finsuppStrictBound u hNeInProof
  have hCover := placeMaxPrimrecSucc.valueNeZero_368 (S.w d) u hNeInProof
  have key : lam D (sumIdentityUnfoldEq (S.w d) u) = lam D (sumIdentityUnfoldEq S.finsuppStrictBound u) -
      (subringIdentity D (sumIdentityUnfoldEq S.finsuppStrictBound u 1 / sumIdentityUnfoldEq (S.w d) u 1) - subringIdentity D (sumIdentityUnfoldEq S.finsuppStrictBound u 3 / sumIdentityUnfoldEq (S.w d) u 3)) := by
    simp only [lam]
    rw [placeMaxPrimrecSucc.subringIdentityIdentity_217 (hCover 1) (hCover 3),
      placeMaxPrimrecSucc.subringIdentityIdentity_217 (nz 1) (nz 3),
      placeMaxPrimrecSucc.subringIdentityIdentity_217 (nz 1) (hCover 1),
      placeMaxPrimrecSucc.subringIdentityIdentity_217 (nz 3) (hCover 3)]
    ring
  have hE := placeMaxPrimrecSucc.valuationMapZeroLt S d (Valuation.map_sub_lt _ s1 s3Impl)
  rw [key, Valuation.map_sub_eq_of_lt_left _ hE]

theorem mapDivDivLeOneLe {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F}
    (hT : ∀ g ∈ T, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F} (hb : b ≠ 0) (hm : a / b ∈ T)
    (h : w a ≤ w b) : w' a ≤ w' b := by
  have h1 : w (a / b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
    exact h
  have h2 := (hT _ hm).1 h1
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))] at h2

theorem lamIdentity_124 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    (∀ y d, (C.S y).w d (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) = (C.S y).w d (lam D (sumIdentityUnfoldEq ((C.S y).w d) u))) ∧
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ univImageUniv D ((C.S y).δ d) (C.q y d) u,
      (C.S y).w d h = (C.S y).w d (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) ∧
      (C.S y').w d' h = (C.S y').w d' (lam D (sumIdentityUnfoldEq (C.S y').finsuppStrictBound u)) := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hz
  have hNeInProof := arithmeticLevelSeven_35.ne
  have hSymbol_14 := hG.1.2.2.2.2.2
  have first : ∀ y d, (C.S y).w d (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) =
      (C.S y).w d (lam D (sumIdentityUnfoldEq ((C.S y).w d) u)) := by
    intro y d
    obtain ⟨⟨q0, hq0Impl⟩, hlowImpl⟩ := placeMaxPrimrecSucc.permLeArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y
    have finrankLog_3 := (hlowImpl q0 hq0Impl).1
    have hsmImpl : (C.S y).finsuppStrictBound 2 < 1 := placeMaxPrimrecSucc.oneStrictBound_49 (C.S y)
    have hnn := (hz y).1
    have hT := (hSymbol_14 K F D u arithmeticLevelSeven_35 (C.S y).finsuppStrictBound (C.S y).δ0 q0 hsmImpl (C.S y).subgroupEquivIdentity hq0Impl finrankLog_3 hnn).1
    obtain ⟨hL, -, hep, -⟩ :=
      subringIdentityEqLam hG K F D u arithmeticLevelSeven_35 (C.S y).finsuppStrictBound (C.S y).δ0 q0 hsmImpl (C.S y).subgroupEquivIdentity hq0Impl finrankLog_3 hnn
    rw [hep] at hT
    obtain ⟨hs1, hsa, hsbImpl⟩ := maxBound_63 (C.S y).finsuppStrictBound u (hNeInProof 0)
    apply lamIdentity_74 (C.S y) d u hNeInProof hL
    · intro ht
      refine subringIdentityLtL_2 D _ ht hs1 (hsa.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_left _ _) hT
    · intro ht
      refine subringIdentityLtL_2 D _ ht hs1 (hsbImpl.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_right _ _) hT
  refine ⟨first, ?_⟩
  have HdImpl : ∀ y (d : (C.S y).Dir) (i k : Fin 4), (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      (C.S y).w d (subringIdentity D (u i / u k)) = (C.S y).w d (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) ∧
        (C.S y).w d (subringIdentity D (u i / u k)) ≠ 0 := by
    intro y d i k hi hk h0 h1 h2 h3
    have hsmImpl : (C.S y).w d 2 < 1 := by
      rw [placeMaxPrimrecSucc.constMapOfNatEq]
      exact placeMaxPrimrecSucc.oneStrictBound_49 _
    obtain ⟨hL, hom, -, -⟩ := subringIdentityEqLam hG K F D u arithmeticLevelSeven_35 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      hsmImpl ((C.S y).ap d) (C.frob y d)
      (placeMaxPrimrecSucc.permGt_2 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y d).1 ((hz y).2 d)
    have e := hom i k hi hk h0 h1 h2 h3
    exact ⟨e.trans (first y d).symm, e ▸ hL⟩
  intro y d y' d' he
  obtain ⟨-, -, hEdge_11, -, hE⟩ := C.edge ⟨y, d⟩ ⟨y', d'⟩ he
  have mem : ∀ i j : Fin 4, u j / u i ∈ univImageUniv D ((C.S y).δ d) (C.q y d) u := fun i j =>
    xMembership_50 (univImageIdentity_4 (xEqUnivImage_2 (arithmeticMembership_5 D _ u j j j).2.1)
      (xEqUnivImage_2 (arithmeticMembership_5 D _ u i i i).2.1)) (by norm_num)
      (div_ne_zero (hNeInProof j) (hNeInProof i))
  have tr : ∀ i j : Fin 4, (C.S y).w d (u j) ≤ (C.S y).w d (u i) →
      (C.S y').w d' (u j) ≤ (C.S y').w d' (u i) := fun i j h =>
    mapDivDivLeOneLe (fun g hg => (hE g hg).2.2) (hNeInProof i) (mem i j) h
  have go : ∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      ∃ h ∈ univImageUniv D ((C.S y).δ d) (C.q y d) u,
        (C.S y).w d h = (C.S y).w d (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) ∧
        (C.S y').w d' h = (C.S y').w d' (lam D (sumIdentityUnfoldEq (C.S y').finsuppStrictBound u)) := by
    intro i k hi hk h0 h1 h2 h3
    obtain ⟨e, ne⟩ := HdImpl y d i k hi hk h0 h1 h2 h3
    refine ⟨subringIdentity D (u i / u k), xMembership_50
      (xEqUnivImage_2 (arithmeticMembership_5 D _ u i k k).2.2.2.1) (by norm_num)
      ((Valuation.ne_zero_iff _).1 ne), e, ?_⟩
    exact (HdImpl y' d' i k hi hk (tr _ _ h0) (tr _ _ h1) (tr _ _ h2) (tr _ _ h3)).1
  rcases le_total ((C.S y).w d (u 0)) ((C.S y).w d (u 1)) with h01Impl | h01Impl <;>
    rcases le_total ((C.S y).w d (u 2)) ((C.S y).w d (u 3)) with h23 | h23
  · exact go 1 3 (Or.inr rfl) (Or.inr rfl) h01Impl le_rfl h23 le_rfl
  · exact go 1 2 (Or.inr rfl) (Or.inl rfl) h01Impl le_rfl le_rfl h23
  · exact go 0 3 (Or.inl rfl) (Or.inr rfl) le_rfl h01Impl h23 le_rfl
  · exact go 0 2 (Or.inl rfl) (Or.inl rfl) le_rfl h01Impl le_rfl h23

def GetCondition {F : Type} [Field F] (N : ℕ) (L : List F) (g : F) : Prop :=
  ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i

theorem gMemUnivImage_5 {F : Type} [Field F] {N : ℕ} {L : List F} {g : F}
    (h : GetCondition N L g) : g ∈ univImage N L := by
  obtain ⟨e, he, -, hg⟩ := h
  exact ⟨e, he, hg⟩

theorem getCondition_5 {F : Type} [Field F] {a b : ℕ} {L : List F} {g : F} (hab : a ≤ b)
    (h : GetCondition a L g) : GetCondition b L g := by
  obtain ⟨e, he, hz, hg⟩ := h
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), hz, hg⟩

theorem getCondition_3 {F : Type} [Field F] {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) :
    GetCondition 1 L x := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
  refine ⟨Pi.single n 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · by_cases h : i = n
    · subst h; exact absurd (hn ▸ hi) h0
    · simp [h]
  · rw [Fintype.prod_eq_single n (fun i hi => by simp [hi]), ← hn]
    simp

theorem getCondition_2 {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : GetCondition a L g) (hh : GetCondition b L h) : GetCondition (a + b) L (g * h) := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  obtain ⟨f, hf, hz', rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [hz i hi, hz' i hi], ?_⟩
  · simp only [Pi.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [hz i h0, hz' i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

theorem getCondition {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : GetCondition a L g) : GetCondition a L g⁻¹ := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa [abs_neg] using he i, fun i hi => by simp [hz i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem getCondition_4 {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : GetCondition a L g) (hh : GetCondition b L h) : GetCondition (a + b) L (g / h) := by
  rw [div_eq_mul_inv]
  exact getCondition_2 hg (getCondition hh)

theorem getCondition_6 {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : GetCondition a L g) (n : ℕ) : GetCondition (n * a) L (g ^ n) := by
  induction n with
  | zero => exact ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact getCondition_2 ih hg

theorem arithmeticMembership_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := by
  simp only [Arithmetic.LevelSeven.rangeEqTop, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))

theorem subringIdentityMemArithmetic {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : subringIdentity D (u i / u j) ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := by
  simp only [Arithmetic.LevelSeven.rangeEqTop, List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨i, Or.inl (Or.inr ⟨j, rfl⟩)⟩)

theorem arithmeticMembership_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) : nonnegativeMaxNonnegative D δ u ∈ Arithmetic.LevelSeven.rangeEqTop D δ u := by
  simp only [Arithmetic.LevelSeven.rangeEqTop, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨0, rfl⟩

theorem primrecSuccEqZero_156 : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, placeMaxPrimrecSucc.primrecSuccEqOfLex_4]
  simp

theorem primrecSuccNonneg_34 {x : Γ} (hx : logLeNatAbs x = 0) (h : x ≤ 1) : 0 ≤ primrecSucc x := by
  by_cases h0 : x = 0
  · rw [h0]; simp [primrecSucc]
  unfold logLeNatAbs at hx
  unfold primrecSucc
  rw [dif_neg h0] at hx ⊢
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_one, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp at h
  rcases h with h | ⟨_, h⟩
  · linarith
  · linarith

theorem primrecSuccIdentity_20 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b :=
  (placeMaxPrimrecSucc.mulEqPrimrecSucc_10 ha hb).2

theorem primrecSuccIdentity_85 {a : Γ} (ha : a ≠ 0) : primrecSucc a⁻¹ = -primrecSucc a := by
  have h := primrecSuccIdentity_20 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, primrecSuccEqZero_156] at h
  linarith

theorem primrecSuccIdentity_86 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a / b) = primrecSucc a - primrecSucc b := by
  rw [div_eq_mul_inv, primrecSuccIdentity_20 ha (inv_ne_zero hb), primrecSuccIdentity_85 hb]
  ring

theorem primrecSuccIdentity_84 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => rw [pow_zero, primrecSuccEqZero_156]; simp
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_20 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem primrecSuccNonneg_36 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B) (S : DualNumberInProof 2 K F D)
    (fderivGt : F → F) (d : S.Dir) (h : SubalgebraBaseCondition S fderivGt B d) (w' : Valuation F Γ) :
    0 ≤ primrecSucc (S.w d (lam D (sumIdentityUnfoldEq w' u))) := by
  obtain ⟨R, hR, houseCoeff⟩ := h
  obtain ⟨a, ha⟩ : ∃ i, sumIdentityUnfoldEq w' u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, sumIdentityUnfoldEq w' u 3 = u i := ⟨_, rfl⟩
  have hl : lam D (sumIdentityUnfoldEq w' u) = D (u a / u b) * (u b / u a) := by
    rw [show lam D (sumIdentityUnfoldEq w' u) = D (sumIdentityUnfoldEq w' u 1 / sumIdentityUnfoldEq w' u 3) / (sumIdentityUnfoldEq w' u 1 / sumIdentityUnfoldEq w' u 3) from rfl,
      ha, hb, div_eq_mul_inv (D _), inv_div]
  have mem : ∀ i, u i ∈ R ∧ (u i)⁻¹ ∈ R := fun i => hR (u i) (hB (Or.inl ⟨i, rfl⟩))
  have hU : u a / u b ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem a).1 (mem b).2
  have hU' : u b / u a ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem b).1 (mem a).2
  have logInProof_159 : lam D (sumIdentityUnfoldEq w' u) ∈ R := by rw [hl]; exact R.mul_mem (houseCoeff _ hU).1 hU'
  exact (houseCoeff _ logInProof_159).2.2.2

theorem primrecSuccNonneg_49 (hG : placeMax) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (arithmeticLevelSeven_35 : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (isIntegralInProof_181 : PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e)) {w : Valuation F Γ} {δ q : F → F}
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (hlowImpl : SubmoduleCondition D w δ q u)
    (hnn : Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u) (hflatImpl : primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ u) = 0)
    (v : Valuation F Γ) (hvImpl : PlaceImpl K v) (ht : ∃ t, primrecSucc (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (hT : ∀ g ∈ univImageUniv D δ q u, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ primrecSucc (w (lam D (sumIdentityUnfoldEq w u))) := by
  have hNeInProof := arithmeticLevelSeven_35.ne
  have hQ : ∀ {N : ℕ} {g : F}, GetCondition N (Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)) g →
      N ≤ 400 → g ∈ univImageUniv D δ q u := fun h hN => gMemUnivImage_5 (getCondition_5 hN h)
  have hMemOfMemNhdsWithinIdentity : ∀ i, GetCondition 1 (Arithmetic.LevelSeven.rangeEqTop D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ)) (u i) :=
    fun i => getCondition_3 (List.mem_append_left _ (arithmeticMembership_6 D δ u i)) (hNeInProof i)
  have hSymbol_20 : ∀ i j, u i / u j ∈ univImageUniv D δ q u := fun i j =>
    hQ (getCondition_4 (hMemOfMemNhdsWithinIdentity i) (hMemOfMemNhdsWithinIdentity j)) (by norm_num)
  have hValuationDistinct_23 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun h => (Valuation.ne_zero_iff w).2 h
  have valueNeZero_50 : ∀ {x : F}, x ≠ 0 → v x ≠ 0 := fun h => (Valuation.ne_zero_iff v).2 h
  obtain ⟨a, ha⟩ : ∃ i, sumIdentityUnfoldEq w u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, sumIdentityUnfoldEq w u 3 = u i := ⟨_, rfl⟩
  have hlam : lam D (sumIdentityUnfoldEq w u) = subringIdentity D (u a / u b) := by
    rw [show lam D (sumIdentityUnfoldEq w u) = subringIdentity D (sumIdentityUnfoldEq w u 1 / sumIdentityUnfoldEq w u 3) from rfl, ha, hb]
  obtain ⟨hSumNonnegIdentity_8, -, hep, -⟩ := subringIdentityEqLam hG K F D u arithmeticLevelSeven_35 w δ q h2 hap hfr hlowImpl hnn
  rw [hlam] at hSumNonnegIdentity_8 hep ⊢
  have dirInProof_9 : Arithmetic.LevelSeven.dEqAdd D w δ u ≠ 0 := (hG.1.2.1 K F D u arithmeticLevelSeven_35 w δ q h2 hap hfr).1
  have hSymbol_14 := hG.1.2.2.2.2.2 K F D u arithmeticLevelSeven_35 w δ q h2 hap hfr hlowImpl hnn
  have hnA : maxCoordinateValuation w u = max (w (u a)) (w (u b)) := by
    rw [placeMaxPrimrecSucc.maxIdentity_261, ← placeMaxPrimrecSucc.maxIdentity_72 w u,
      ← placeMaxPrimrecSucc.maxIdentity_115 w u, ha, hb]
  have hscImpl : smallerPairValuationRatio w u = min (w (u a)) (w (u b)) / max (w (u a)) (w (u b)) := by
    unfold smallerPairValuationRatio
    rw [hnA, ← placeMaxPrimrecSucc.maxIdentity_72 w u, ← placeMaxPrimrecSucc.maxIdentity_115 w u,
      ha, hb]
  obtain ⟨k, l, existsDenCast, hSymbol_61, hSymbol_78⟩ : ∃ k l, ((k = a ∧ l = b) ∨ (k = b ∧ l = a)) ∧
      smallerPairValuationRatio w u = w (u k / u l) ∧ maxCoordinateValuation w u = w (u l) := by
    rcases le_total (w (u a)) (w (u b)) with h | h
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, by rw [hscImpl, min_eq_left h, max_eq_right h, map_div₀],
        by rw [hnA, max_eq_right h]⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by rw [hscImpl, min_eq_right h, max_eq_left h, map_div₀],
        by rw [hnA, max_eq_left h]⟩
  have hvle : ∀ i, v (u i) ≤ v (u l) := by
    intro i
    have hw : w (u i / u l) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (hNeInProof l)), ← hSymbol_78]
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have hv1 := (hT _ (hSymbol_20 i l)).2 hw
    rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff v).2 (hNeInProof l))] at hv1
  have hEquivIdentity_9 : maxCoordinateValuation v u = v (u l) :=
    le_antisymm (Finset.sup_le fun i _ => hvle i) (Finset.le_sup (f := fun i => v (u i))
      (Finset.mem_univ l))
  have hPrimrecSuccIdentity_29 : primrecSucc (smallerPairValuationRatio w u) = primrecSucc (v (u k)) - primrecSucc (v (u l)) := by
    rw [hSymbol_61, (hT _ (hSymbol_20 k l)).1, map_div₀, primrecSuccIdentity_86 (valueNeZero_50 (hNeInProof k)) (valueNeZero_50 (hNeInProof l))]
  have hordImpl : primrecSucc (smallerPairValuationRatio w u) = 0 ∨ 7 ≤ primrecSucc (smallerPairValuationRatio w u) := by
    have h := isIntegralInProof_181 v hvImpl (by obtain ⟨t, ht⟩ := ht; exact ⟨t, by rw [ht]⟩) k
    rw [hPrimrecSuccIdentity_29, ← hEquivIdentity_9]
    exact h
  have hU0Impl : u a / u b ≠ 0 := div_ne_zero (hNeInProof a) (hNeInProof b)
  have pEqZero_2 : subringIdentity D (u a / u b) ≠ 0 := fun h => hSumNonnegIdentity_8 (by rw [h, map_zero])
  have hDU : D (u a / u b) ≠ 0 := fun h => pEqZero_2 (by simp [subringIdentity, h])
  have hSubringIdentityIdentity_39 : subringIdentity D (u a / u b) ∈ univImageUniv D δ q u :=
    hQ (getCondition_3 (List.mem_append_left _ (subringIdentityMemArithmetic D δ u a b)) pEqZero_2)
      (by norm_num)
  have hAevalIdentity_111 : primrecSucc (w (subringIdentity D (u a / u b))) = primrecSucc (v (D (u a / u b))) - primrecSucc (v (u a / u b)) := by
    rw [(hT _ hSubringIdentityIdentity_39).1, show subringIdentity D (u a / u b) = D (u a / u b) / (u a / u b) from rfl, map_div₀,
      primrecSuccIdentity_86 (valueNeZero_50 hDU) (valueNeZero_50 hU0Impl)]
  have hvU : primrecSucc (v (u a / u b)) = primrecSucc (v (u a)) - primrecSucc (v (u b)) := by
    rw [map_div₀, primrecSuccIdentity_86 (valueNeZero_50 (hNeInProof a)) (valueNeZero_50 (hNeInProof b))]
  have hScNeZero : smallerPairValuationRatio w u ≠ 0 := by rw [hSymbol_61]; exact hValuationDistinct_23 (div_ne_zero (hNeInProof k) (hNeInProof l))
  have hSubringIdentityDistinct_3 : w (subringIdentity D (u a / u b)) ≠ 0 := hSumNonnegIdentity_8
  set P := smallerPairValuationRatio w u * (smallerPairValuationRatio w u * w (subringIdentity D (u a / u b)) ^ 7) with hP
  have hMulNeNeZeroPow : smallerPairValuationRatio w u * Arithmetic.LevelSeven.maxWronskianRatio D w u = P := by rw [hep]
  have hP0 : P ≠ 0 := mul_ne_zero hScNeZero (mul_ne_zero hScNeZero (pow_ne_zero _ hSubringIdentityDistinct_3))
  have continuousOnIdentity : primrecSucc P = 2 * primrecSucc (smallerPairValuationRatio w u) + 7 * primrecSucc (w (subringIdentity D (u a / u b))) := by
    rw [hP, primrecSuccIdentity_20 hScNeZero (mul_ne_zero hScNeZero (pow_ne_zero _ hSubringIdentityDistinct_3)),
      primrecSuccIdentity_20 hScNeZero (pow_ne_zero _ hSubringIdentityDistinct_3), primrecSuccIdentity_84 hSubringIdentityDistinct_3]
    push_cast
    ring
  have hkeyImpl : primrecSucc P ≤ 0 := by
    by_cases hN : CondSuccCondition D w u
    · obtain ⟨hR, hjs, -, -⟩ := hSymbol_14.2.2 hN
      rw [hMulNeNeZeroPow] at hR hjs
      have hMaxNonnegativeIdentity : Arithmetic.LevelSeven.maxNonnegative D w δ u =
          w ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7 * u l ^ 3) := by
        unfold Arithmetic.LevelSeven.maxNonnegative
        rw [if_pos hN, hSymbol_78, map_mul w _ (u l ^ 3), map_pow w (u l)]
      rw [hMaxNonnegativeIdentity] at hR hjs
      have inlInr : w ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7 * u l ^ 3) ≠ 0 := by
        intro h0
        apply dirInProof_9
        rw [hR, h0]
        simp
      have hJ0Impl : nonnegativeMaxNonnegative D δ u ≠ 0 := by
        intro h0
        apply inlInr
        simp [h0]
      have constInProof : GetCondition 14 (Arithmetic.LevelSeven.rangeEqTop D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ))
          ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7 * u l ^ 3) := by
        rw [Fin.prod_univ_four]
        exact getCondition_2 (getCondition_2 (getCondition_2 (getCondition_2
          (getCondition_2 (hMemOfMemNhdsWithinIdentity 0) (hMemOfMemNhdsWithinIdentity 1)) (hMemOfMemNhdsWithinIdentity 2)) (hMemOfMemNhdsWithinIdentity 3))
          (getCondition_6 (getCondition_3 (List.mem_append_left _ (arithmeticMembership_4 D δ u))
            hJ0Impl) 7)) (getCondition_6 (hMemOfMemNhdsWithinIdentity l) 3)
      have constInProof_2 : GetCondition 11 (Arithmetic.LevelSeven.rangeEqTop D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ))
          (u k / u l * (u k / u l * subringIdentity D (u a / u b) ^ 7)) :=
        getCondition_2 (getCondition_4 (hMemOfMemNhdsWithinIdentity k) (hMemOfMemNhdsWithinIdentity l)) (getCondition_2
          (getCondition_4 (hMemOfMemNhdsWithinIdentity k) (hMemOfMemNhdsWithinIdentity l)) (getCondition_6 (getCondition_3
            (List.mem_append_left _ (subringIdentityMemArithmetic D δ u a b)) pEqZero_2) 7))
      have hwP : w (u k / u l * (u k / u l * subringIdentity D (u a / u b) ^ 7)) = P := by
        rw [hP, map_mul, map_mul, map_pow, ← hSymbol_61]
      have gg := hQ (getCondition_4 constInProof constInProof_2) (by norm_num)
      have hlt : w ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7 * u l ^ 3 /
          (u k / u l * (u k / u l * subringIdentity D (u a / u b) ^ 7))) ≤ 1 := by
        rw [map_div₀, hwP]
        exact ((div_lt_one₀ (zero_lt_iff.2 hP0)).2 hjs).le
      have hgeImpl := primrecSuccNonneg_34 (hvImpl.1 _) ((hT _ gg).2 hlt)
      rw [← (hT _ gg).1, map_div₀, hwP, primrecSuccIdentity_86 inlInr hP0] at hgeImpl
      have hElimGtFlag : primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ u) =
          6 * primrecSucc P + 8 * primrecSucc (w ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7 * u l ^ 3)) := by
        rw [hR, primrecSuccIdentity_20 (pow_ne_zero _ hP0) (pow_ne_zero _ inlInr),
          primrecSuccIdentity_84 hP0, primrecSuccIdentity_84 inlInr]
        push_cast
        ring
      omega
    · obtain ⟨-, hR⟩ := hSymbol_14.2.1 hN
      rw [hMulNeNeZeroPow] at hR
      rw [hR, primrecSuccIdentity_84 hP0] at hflatImpl
      omega
  have hExpIdentity_21 := (hD _ hDU).2
  have hPrimrecSuccIdentity_58 : primrecSucc (smallerPairValuationRatio w u) = 0 := by omega
  have hab : primrecSucc (v (u a)) = primrecSucc (v (u b)) := by
    rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hD0 := (hD _ hDU).1 (by omega)
  omega

theorem primrecSuccNonneg_46 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ primrecSucc ((C.S y).w d (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u))) := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hz y d hd
  rcases C.kinds y d with he | hf | ⟨v, hvImpl, ht, hD, -, hT⟩
  · exact absurd he hd
  · exact primrecSuccNonneg_36 hB (C.S y) (C.q y d) d hf (C.S y).finsuppStrictBound
  · rw [(lamIdentity_124 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hz).1 y d]
    have hflatImpl : primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
      ((hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C).1.2 y).1 d
    have hsmImpl : (C.S y).w d 2 < 1 := by
      rw [placeMaxPrimrecSucc.constMapOfNatEq_2]
      exact placeMaxPrimrecSucc.oneStrictBound_49 (C.S y)
    exact primrecSuccNonneg_49 hG arithmeticLevelSeven_35 isIntegralInProof_181 hsmImpl ((C.S y).ap d) (C.frob y d)
      (placeMaxPrimrecSucc.permGt_2 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y d).1 ((hz y).2 d) hflatImpl
      v hvImpl ht hD hT

theorem valueEqZero_1169 {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (h0 : ∀ d, 0 ≤ f d) (hs : ∑ᶠ d, f d = 0) (d : α) : f d = 0 := by
  have := single_le_finsum d (f := f) hfin h0
  have := h0 d
  omega

theorem lenIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T)
    (g : C.V → F)
    (edgeInProof_7 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (d : (C.S y).Dir) (y' : C.V) (d' : (C.S y').Dir) (he : C.Edge ⟨y, d⟩ ⟨y', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ logLeNatAbs ((C.S y').finsuppStrictBound (g y')) =
      logLeNatAbs ((C.S y).finsuppStrictBound (g y)) - len * (primrecSucc ((C.S y).w d (g y)) : ℝ) := by
  obtain ⟨h, hT, h1, h2⟩ := edgeInProof_7 y d y' d' he
  obtain ⟨-, -, len, hlen, hl⟩ := C.edge _ _ he
  have hl2Impl := (hl h hT).2.1
  simp only at hl2Impl
  rw [h1, h2, (C.S y').size, (C.S y).size] at hl2Impl
  exact ⟨len, hlen, hl2Impl⟩

theorem primrecSuccNonneg_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T)
    (g : C.V → F)
    (hend : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ primrecSucc ((C.S y).w d (g y)))
    (edgeInProof_7 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (g z)) ≤ logLeNatAbs ((C.S y).finsuppStrictBound (g y))) (d : (C.S y).Dir) :
    0 ≤ primrecSucc ((C.S y).w d (g y)) := by
  by_cases he : ∃ e', C.Edge ⟨y, d⟩ e'
  · obtain ⟨⟨y', d'⟩, he⟩ := he
    obtain ⟨len, hlen, hl⟩ := lenIdentity_6 C g edgeInProof_7 y d y' d' he
    have hz := hy y'
    have hpos : (0 : ℝ) ≤ len * (primrecSucc ((C.S y).w d (g y)) : ℝ) := by linarith
    have : (0 : ℝ) ≤ (primrecSucc ((C.S y).w d (g y)) : ℝ) := (mul_nonneg_iff_of_pos_left hlen).mp hpos
    exact_mod_cast this
  · exact hend y d he

theorem primrecSuccIdentity_65 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T)
    (g : C.V → F)
    (hend : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ primrecSucc ((C.S y).w d (g y)))
    (edgeInProof_7 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (g z)) ≤ logLeNatAbs ((C.S y).finsuppStrictBound (g y))) :
    (∀ d, primrecSucc ((C.S y).w d (g y)) = 0) ∧ ∀ d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ →
      logLeNatAbs ((C.S y').finsuppStrictBound (g y')) = logLeNatAbs ((C.S y).finsuppStrictBound (g y)) := by
  have h0 : ∀ d, primrecSucc ((C.S y).w d (g y)) = 0 := fun d =>
    valueEqZero_1169 (fun d => primrecSucc ((C.S y).w d (g y))) ((C.S y).fin (g y))
      (primrecSuccNonneg_16 C g hend edgeInProof_7 y hy) ((C.S y).sum (g y)) d
  refine ⟨h0, fun d y' d' he => ?_⟩
  obtain ⟨len, -, hl⟩ := lenIdentity_6 C g edgeInProof_7 y d y' d' he
  rw [hl, h0 d]
  simp

theorem rootIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) (g : C.V → F)
    (hg : ∀ y, g y ≠ 0)
    (hend : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ primrecSucc ((C.S y).w d (g y)))
    (edgeInProof_7 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y')) :
    ∀ y, logLeNatAbs ((C.S y).finsuppStrictBound (g y)) = logLeNatAbs ((C.S C.root).finsuppStrictBound (g C.root)) ∧
      ∀ d, primrecSucc ((C.S y).w d (g y)) = 0 := by
  haveI : Nonempty C.V := ⟨C.root⟩
  haveI := C.finite
  obtain ⟨algebraMapAddApply, hymImpl⟩ := Finite.exists_max (fun z => logLeNatAbs ((C.S z).finsuppStrictBound (g z)))
  have hstepImpl : ∀ a b, (∃ d d', C.Edge ⟨a, d⟩ ⟨b, d'⟩) →
      (logLeNatAbs ((C.S a).finsuppStrictBound (g a)) = logLeNatAbs ((C.S algebraMapAddApply).finsuppStrictBound (g algebraMapAddApply)) ↔
        logLeNatAbs ((C.S b).finsuppStrictBound (g b)) = logLeNatAbs ((C.S algebraMapAddApply).finsuppStrictBound (g algebraMapAddApply))) := by
    rintro a b ⟨d, d', he⟩
    constructor
    · intro ha
      have hmax : ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (g z)) ≤ logLeNatAbs ((C.S a).finsuppStrictBound (g a)) := fun z => ha ▸ hymImpl z
      rw [(primrecSuccIdentity_65 C g hend edgeInProof_7 a hmax).2 d b d' he, ha]
    · intro hb
      have hmax : ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (g z)) ≤ logLeNatAbs ((C.S b).finsuppStrictBound (g b)) := fun z => hb ▸ hymImpl z
      rw [(primrecSuccIdentity_65 C g hend edgeInProof_7 b hmax).2 d' a d (C.symm _ _ he), hb]
  have oneLeExpExp : ∀ x, (logLeNatAbs ((C.S C.root).finsuppStrictBound (g C.root)) = logLeNatAbs ((C.S algebraMapAddApply).finsuppStrictBound (g algebraMapAddApply)) ↔
      logLeNatAbs ((C.S x).finsuppStrictBound (g x)) = logLeNatAbs ((C.S algebraMapAddApply).finsuppStrictBound (g algebraMapAddApply))) := by
    intro x
    induction C.conn x with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (hstepImpl _ _ hbc)
  have hr := (oneLeExpExp algebraMapAddApply).mpr rfl
  intro y
  have hy := (oneLeExpExp y).mp hr
  refine ⟨hy.trans hr.symm, ?_⟩
  have hmax : ∀ z, logLeNatAbs ((C.S z).finsuppStrictBound (g z)) ≤ logLeNatAbs ((C.S y).finsuppStrictBound (g y)) := fun z => hy ▸ hymImpl z
  exact (primrecSuccIdentity_65 C g hend edgeInProof_7 y hmax).1

theorem mulEqAdd_113 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp [logLeNatAbs]
  rfl

theorem primrecSuccIdentity_79 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero,
    ← neg_add]
  rfl

theorem powEqMul_44 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [logLeNatAbs]; rfl
  | succ n ih =>
    rw [pow_succ, mulEqAdd_113 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem primrecSuccIdentity_83 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simp [primrecSucc]; rfl
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_79 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem mBound_28 {X L : Γ} (hX : X ≠ 0) (hL : L ≠ 0) (hClosedBallMembership : primrecSucc X = 0)
    (hL0Impl : primrecSucc L = 0) : ∃ Θ : Γ, Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ X = Θ ^ 28 * L ^ 98 ∧
      ∀ M : Γ, M ≠ 0 → primrecSucc M = 0 → X ≤ M ^ 28 * L ^ 98 → Θ ≤ M := by
  set Θ : Γ := ((Multiplicative.ofAdd (toLex (((logLeNatAbs X - 98 * logLeNatAbs L) / 28 : ℝ), (0 : ℤ))) :
    Multiplicative (ℝ ×ₗ ℤ)) : Γ) with hFinitePlace_23
  have hΘ : Θ ≠ 0 := WithZero.coe_ne_zero
  have hMvPolynomialEqBy_8 : logLeNatAbs Θ = (logLeNatAbs X - 98 * logLeNatAbs L) / 28 := by simp [hFinitePlace_23, logLeNatAbs]
  have hPrimrecSuccEqZero_11 : primrecSucc Θ = 0 := by simp [hFinitePlace_23, primrecSucc]
  have hP : ∀ M : Γ, M ≠ 0 → M ^ 28 * L ^ 98 ≠ 0 := fun M hM =>
    mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hL)
  have hPl : ∀ M : Γ, M ≠ 0 → logLeNatAbs (M ^ 28 * L ^ 98) = 28 * logLeNatAbs M + 98 * logLeNatAbs L := fun M hM => by
    rw [mulEqAdd_113 (pow_ne_zero _ hM) (pow_ne_zero _ hL), powEqMul_44 hM,
      powEqMul_44 hL]
    push_cast
    ring
  refine ⟨Θ, hΘ, hPrimrecSuccEqZero_11, ?_, fun M hM hM0Impl hXLePow => ?_⟩
  · refine aEqB_117 _ _ hX (hP Θ hΘ) ?_ ?_
    · rw [hPl Θ hΘ, hMvPolynomialEqBy_8]; ring
    · rw [primrecSuccIdentity_79 (pow_ne_zero _ hΘ) (pow_ne_zero _ hL), primrecSuccIdentity_83 hΘ,
        primrecSuccIdentity_83 hL, hPrimrecSuccEqZero_11, hL0Impl, hClosedBallMembership]
      simp
  · apply TwoAdicUniformBounds.xLeY_36 hΘ hM hPrimrecSuccEqZero_11 hM0Impl
    have h := TwoAdicUniformBounds.leAntisymmZeroLeLe_3 hX hXLePow
    rw [hPl M hM] at h
    rw [hMvPolynomialEqBy_8]
    linarith

theorem lamNePrimrecSucc_3 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2) →
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → primrecSucc L = 0 → (∀ y, (C.S y).finsuppStrictBound (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) = L ∧
      ∀ d, (C.S y).w d (lam D (sumIdentityUnfoldEq ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ Θ ≤ (C.S C.root).finsuppStrictBound 2 ∧
      ∀ y, Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hx hz L hL hIcoMembership_2 basisInProof_18
  obtain ⟨x, d, hxd⟩ := hx
  have hQ' := hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C
  obtain ⟨X, hXv⟩ := hQ'.1.1
  have hBA := placeMaxPrimrecSucc.dirEqArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C x d
  have hX : X ≠ 0 := by rw [← hXv x]; exact hBA.2
  have hClosedBallMembership : primrecSucc X = 0 := by
    have hodd : primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S x).w d) ((C.S x).δ d) u) = 0 := hQ'.1.2 x |>.1 d
    rw [← hXv x, ← hBA.1]; exact hodd
  obtain ⟨Θ, hΘ, hPrimrecSuccEqZero_11, hLogEqBy_41, hminImpl⟩ := mBound_28 hX hL hClosedBallMembership hIcoMembership_2
  have htwo := placeMaxPrimrecSucc.constMapOfNatEq_2 (C.S x) d
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hsmImpl : (C.S x).w d 2 < 1 := by
    rw [htwo]; simpa using (C.S x).small
  have hBC := (placeMaxPrimrecSucc.permGt_2 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C x d).1
  have hH := (subringIdentityEqLam hG K F D u arithmeticLevelSeven_35 ((C.S x).w d) ((C.S x).δ d) (C.q x d) hsmImpl
    ((C.S x).ap d) (C.frob x d) hBC ((hz x).2 d)).2.2.2
  rw [(basisInProof_18 x).2 d, hBA.1, hXv x] at hH
  have hle : X ≤ ((C.S C.root).finsuppStrictBound 2) ^ 28 * L ^ 98 := by
    refine hH.trans (mul_le_mul_left (pow_le_pow_left' ?_ 28) _)
    rw [algebraMapMapOfNatEq u C C.root x, ← htwo]
    exact hxd
  refine ⟨Θ, hΘ, hPrimrecSuccEqZero_11, hminImpl _ ((Valuation.ne_zero_iff _).mpr h2) ((C.S C.root).hPrimrecSuccEqZero 2) hle,
    fun y => ?_⟩
  rw [hXv y, hLogEqBy_41]

theorem unfoldMaxEqRightMem {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], smallerPairValuationRatio w b = smallerPairValuationRatio w u := by
  have hl := placeMaxPrimrecSucc.unfoldPermLe w u
  have hs : smallerPairValuationRatio w (sumIdentityUnfoldEq w u) = smallerPairValuationRatio w u := by
    unfold smallerPairValuationRatio
    rw [placeMaxPrimrecSucc.unfoldEquivEq_4, max_eq_right hl.1, max_eq_right hl.2,
      placeMaxPrimrecSucc.maxIdentity_72, placeMaxPrimrecSucc.maxIdentity_115]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hs
  · rw [← hs]
    unfold smallerPairValuationRatio
    rw [placeMaxPrimrecSucc.maxIdentityMaxCommEq_6]
    show min (max (w (sumIdentityUnfoldEq w u 2)) (w (sumIdentityUnfoldEq w u 3))) (max (w (sumIdentityUnfoldEq w u 0)) (w (sumIdentityUnfoldEq w u 1))) /
      maxCoordinateValuation w (sumIdentityUnfoldEq w u) = _
    rw [min_comm]

theorem arithmeticEqLam_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (h01Impl : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = maxCoordinateValuation w b) (hs : w (b 0 + b 1) < maxCoordinateValuation w b) (hnn : Arithmetic.LevelSeven.pairedWronskianRatio D w b < Arithmetic.LevelSeven.maxWronskianRatio D w b)
    (hep : Arithmetic.LevelSeven.maxWronskianRatio D w b = w (b 1 / b 3 * lam D b ^ 7))
    (coefficientNormInProof : ¬ CondSuccCondition D w b → Arithmetic.LevelSeven.dEqAdd D w δ b = (smallerPairValuationRatio w b * Arithmetic.LevelSeven.maxWronskianRatio D w b) ^ 14)
    (hT2Impl : CondSuccCondition D w b → Arithmetic.LevelSeven.dEqAdd D w δ b = (smallerPairValuationRatio w b * Arithmetic.LevelSeven.maxWronskianRatio D w b) ^ 6 * Arithmetic.LevelSeven.maxNonnegative D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      Arithmetic.LevelSeven.dEqAdd D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * nonnegativeMaxNonnegative D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else Arithmetic.LevelSeven.dEqAdd D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hscImpl := placeMaxPrimrecSucc.unfoldMaxEqRightEq_2 w h01Impl h23 h3
  have argumentInProof_6 : CondSuccCondition D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [hT2Impl (argumentInProof_6.2 hc), hscImpl, hep]
    have hPermIdentity : w (b 0) = w (b 1) := by
      refine le_antisymm h01Impl (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have epsInProof_12 := placeMaxPrimrecSucc.leAntisymmNotLtEq w hsum h23 h3 hs
    have hjs : Arithmetic.LevelSeven.maxNonnegative D w δ b = w (b 1 * b 1 * b 3 * b 3 * nonnegativeMaxNonnegative D δ b ^ 7 * b 3 ^ 3) := by
      unfold Arithmetic.LevelSeven.maxNonnegative
      rw [if_pos (argumentInProof_6.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, hPermIdentity, epsInProof_12]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ CondSuccCondition D w b := fun h => hc (argumentInProof_6.1 h)
    rw [coefficientNormInProof hn, hscImpl, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring


theorem lamEqMul_5 : placeMax → submonoidEnd_2 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), PermArithmeticCondition D w δ q u L Θ → w (u 0 + u 1) < maxCoordinateValuation w u ∧
    ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (b 3) = maxCoordinateValuation w b → Θ ≤ w (b 1 / b 3) ∧
      if w (b 0 + b 1) < w (b 1) then w (b 1 * nonnegativeMaxNonnegative D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3)
      else w (b 1 / b 3) = Θ := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h
  obtain ⟨h2, hap, isIntegralInProof_184, hlowImpl, -, hnn, primeFactorsInProof_7, hL, -, hCardLeR, hΘ, -, hTBound_3⟩ := id h
  have hNeInProof := hu.ne
  have T := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hap isIntegralInProof_184 hlowImpl hnn
  have hH := subringIdentityEqLam hG K F D u hu w δ q h2 hap isIntegralInProof_184 hlowImpl hnn
  have hsy := (hG.1.2.1 K F D u hu w δ q h2 hap isIntegralInProof_184).2.1
  have hle := placeMaxPrimrecSucc.leSupMemUnivLe_18 w u
  have hnA : maxCoordinateValuation w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNeInProof 0))) (hle 0))
  have hs : w (u 0 + u 1) < maxCoordinateValuation w u := by
    by_cases hN : CondSuccCondition D w u
    · exact lt_of_lt_of_le hN.2.1 (hle 1)
    · have hscImpl := (T.2.1 hN).1
      unfold smallerPairValuationRatio at hscImpl
      rw [div_lt_iff₀ (zero_lt_iff.2 hnA), one_mul] at hscImpl
      rcases min_lt_iff.1 hscImpl with h01Impl | h23
      · exact lt_of_le_of_lt (w.map_add _ _) h01Impl
      · have e : u 0 + u 1 = -(u 2 + u 3) := by
          have := hu.eq
          rw [Fin.sum_univ_four] at this
          linear_combination this
        rw [e, Valuation.map_neg]
        exact lt_of_le_of_lt (w.map_add _ _) h23
  have hByIdentity_662 : Θ ≤ smallerPairValuationRatio w u := by
    have hLogEqLogLeSubOneOfPos_4 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
    have hR := hH.2.2.2
    rw [hCardLeR, primeFactorsInProof_7] at hR
    have pointsInProof_14 : Θ ^ 28 ≤ smallerPairValuationRatio w u ^ 28 := by
      by_contra hlt
      push_neg at hlt
      exact absurd hR (not_le.2 (mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 hLogEqLogLeSubOneOfPos_4)))
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 pointsInProof_14
  have hl := placeMaxPrimrecSucc.unfoldPermLe w u
  have hordImpl : ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hl
    · exact ⟨hl.2, hl.1⟩
  have derivationInProof_135 : ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (b 3) = maxCoordinateValuation w b → w (b 1 / b 3) = smallerPairValuationRatio w u :=
    fun b hb h3 => by
      rw [← placeMaxPrimrecSucc.unfoldMaxEqRightEq_2 w (hordImpl b hb).1 (hordImpl b hb).2 h3,
        unfoldMaxEqRightMem w u b hb]
  have hLogEqBy_24 : ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (lam D b) = L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact primeFactorsInProof_7
    · exact (placeMaxPrimrecSucc.lamIdentity_132 D w _).trans primeFactorsInProof_7
  have hL0Impl : w (lam D (sumIdentityUnfoldEq w u)) ≠ 0 := primeFactorsInProof_7 ▸ hL
  refine ⟨hs, fun b hbmImpl h3 => ?_⟩
  have hc1 : Θ ≤ w (b 1 / b 3) := (derivationInProof_135 b hbmImpl h3).symm ▸ hByIdentity_662
  refine ⟨hc1, ?_⟩
  have hSymbol_42 := derivationInProof_135 b hbmImpl h3
  have hlb := hLogEqBy_24 b hbmImpl
  have hSymbol_56 := hordImpl b hbmImpl
  have hBelowIdentity : b = sumIdentityUnfoldEq w u ∨ b = existsFrameFlat (sumIdentityUnfoldEq w u) := by simpa using hbmImpl
  obtain ⟨σ, hTIdentity_2, hsbImpl, nonnegativeInProof_10⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0 + b 1) < maxCoordinateValuation w u ∧ Arithmetic.LevelSeven.pairedWronskianRatio D w b = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    rcases hBelowIdentity with h | h <;> rw [h]
    · exact ⟨_, placeMaxPrimrecSucc.swapIdentity_10 w u,
        by rw [placeMaxPrimrecSucc.addIdentity_989]; exact hs,
        placeMaxPrimrecSucc.arithmeticIdentity_39 D w hNeInProof⟩
    · have hss : Arithmetic.LevelSeven.SubMatrixRelEqCases D (sumIdentityUnfoldEq w u) := by
        rw [placeMaxPrimrecSucc.swapIdentity_10]; exact placeMaxPrimrecSucc.arithmeticLevelSeven_22 hu _
      have e : existsFrameFlat (sumIdentityUnfoldEq w u) 0 + existsFrameFlat (sumIdentityUnfoldEq w u) 1 = -(sumIdentityUnfoldEq w u 0 + sumIdentityUnfoldEq w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show sumIdentityUnfoldEq w u 2 + sumIdentityUnfoldEq w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), sumIdentityUnfoldEq w u = u ∘ π :=
        ⟨_, placeMaxPrimrecSucc.swapIdentity_10 w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [placeMaxPrimrecSucc.swapIdentity_23, hπ]; rfl,
        ?_, ?_⟩
      · rw [e, Valuation.map_neg, placeMaxPrimrecSucc.addIdentity_989]; exact hs
      · rw [placeMaxPrimrecSucc.arithmeticIdentity_9, placeMaxPrimrecSucc.arithmeticIdentity_39 D w hNeInProof]
  subst hTIdentity_2
  have hbs : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) := placeMaxPrimrecSucc.arithmeticLevelSeven_22 hu σ
  have hZModIdentity_17 : SubmoduleCondition D w δ q (u ∘ σ) := placeMaxPrimrecSucc.submoduleCondition_61 hsy hlowImpl σ
  have hnn' : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) := by
    rw [nonnegativeInProof_10, placeMaxPrimrecSucc.arithmeticIdentity_60]; exact hnn
  have T' := hG.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap isIntegralInProof_184 hZModIdentity_17 hnn'
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = w ((u ∘ σ) 1 / (u ∘ σ) 3 * lam D (u ∘ σ) ^ 7) := by
    rw [placeMaxPrimrecSucc.arithmeticIdentity_60, hH.2.2.1, Valuation.map_mul, Valuation.map_pow, hlb,
      hSymbol_42, primeFactorsInProof_7]
  have hr := arithmeticEqLam_3 D w δ hbs.ne hbs.eq hSymbol_56.1 hSymbol_56.2 h3
    (by rw [placeMaxPrimrecSucc.unfoldLeAntisymmEq_51]; exact hsbImpl) hnn' hep (fun h => (T'.2.1 h).2)
    (fun h => (T'.2.2 h).1)
  rw [hsy σ, hCardLeR, hlb] at hr
  have hX : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) hc1)
  have hPowNePowNeZero_13 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have pointsInProof_14 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : w ((u ∘ σ) 0 + (u ∘ σ) 1) < w ((u ∘ σ) 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' pointsInProof_14).1 ?_
    apply mul_right_cancel₀ hPowNePowNeZero_13
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' pointsInProof_14).1 ?_
    apply mul_right_cancel₀ hPowNePowNeZero_13
    rw [← hr]

theorem mBound_30 {F : Type} [Field F] (w : Valuation F Γ) {X E A1 A2 BallEncardCondition BallSigCondition BallDifferentiableOnCondition : F}
    {M : Γ} (h : X = E - A1 - A2 - BallEncardCondition - BallSigCondition - BallDifferentiableOnCondition) (hE : w E ≤ M) (h1 : w A1 ≤ M)
    (h2 : w A2 ≤ M) (h3 : w BallEncardCondition ≤ M) (h4 : w BallSigCondition ≤ M) (h5 : w BallDifferentiableOnCondition ≤ M) : w X ≤ M := by
  rw [h]
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le hE h1) h2) h3) h4) h5

theorem powLeMax_61 {a x y : Γ} (h : a ≤ max x y) : a ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 2)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 2)

theorem gamEqSubringIdentity_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) {a0 a1 a3 : F} (e0 : s 0 = a0) (e1 : s 1 = a1) (e3Impl : s 3 = a3)
    (hU : -a1 / a3 ≠ 0) (hB : (a0 + a1) / a3 ≠ 0) (h1B : 1 + (a0 + a1) / a3 ≠ 0) :
    gam_3 D δ q s * (1 + (a0 + a1) / a3) ^ 2 =
      ((a0 + a1) / a3 * jjImpl D δ (-a1 / a3) ((a0 + a1) / a3)) ^ 2 +
      q (-a1 / a3) / (-a1 / a3) ^ 2 * ((a0 + a1) / a3 * subringIdentity D ((a0 + a1) / a3)) ^ 2 +
      q ((a0 + a1) / a3) * subringIdentity D (-a1 / a3) ^ 2 +
      (a0 + a1) / a3 * subringIdentity D (-a1 / a3) * ((a0 + a1) / a3 * subringIdentity D ((a0 + a1) / a3)) +
      subringIdentity D (-a1 / a3) * ((a0 + a1) / a3 * subringIdentity D ((a0 + a1) / a3)) -
      (a0 + a1) / a3 * subringIdentity D (-a1 / a3) ^ 2 := by
  subst e0 e1 e3Impl
  show (_ / _) * _ = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1B)]
  generalize (s 0 + s 1) / s 3 = B at hB ⊢
  generalize -s 1 / s 3 = U at hU ⊢
  unfold natDegreeIdentity
  field_simp
  ring

theorem subringIdentityIdentity_78 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (y : F) : subringIdentity D (-y) = subringIdentity D y := by
  unfold subringIdentity; rw [map_neg, neg_div_neg_eq]

theorem unfoldSymbolIdentityEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : jjImpl D δ g k = -jjImpl D δ k g := by
  unfold jjImpl; rw [placeMaxPrimrecSucc.symbolIdentity_14 D δ g k]; ring

theorem mulLeSubringIdentity_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (jjImpl D δ (g1 * g2) k - jjImpl D δ g1 k - jjImpl D δ g2 k) ≤ w (subringIdentity D k) := by
  have e : jjImpl D δ (g1 * g2) k - jjImpl D δ g1 k - jjImpl D δ g2 k =
      (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) / 2 := by unfold jjImpl; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl)]
  calc _ ≤ w 2 * w (subringIdentity D k) := placeMaxPrimrecSucc.symbolLeSubringIdentity D h h1 h2 hk
    _ = w (subringIdentity D k) * w 2 := mul_comm _ _

theorem mulLeSubringIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (jjImpl D δ k (g1 * g2) - jjImpl D δ k g1 - jjImpl D δ k g2) ≤ w (subringIdentity D k) := by
  rw [unfoldSymbolIdentityEq D δ k (g1 * g2), unfoldSymbolIdentityEq D δ k g1,
    unfoldSymbolIdentityEq D δ k g2]
  have e : -jjImpl D δ (g1 * g2) k - -jjImpl D δ g1 k - -jjImpl D δ g2 k =
      -(jjImpl D δ (g1 * g2) k - jjImpl D δ g1 k - jjImpl D δ g2 k) := by ring
  rw [e, Valuation.map_neg]
  exact mulLeSubringIdentity_16 D h hw2Impl h1 h2 hk

theorem subringIdentityBound_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    (k : F) : w (jjImpl D δ 1 k) ≤ w (subringIdentity D k) := by
  unfold jjImpl
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl)]
  calc _ ≤ w 2 * w (subringIdentity D k) := placeMaxPrimrecSucc.symbolLeSubringIdentity_2 D h k
    _ = w (subringIdentity D k) * w 2 := mul_comm _ _

theorem subringIdentityBound_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    {k : F} (hk : k ≠ 0) : w (jjImpl D δ (-1) k) ≤ w (subringIdentity D k) := by
  have memComplSingletonIff : (2 : F) ≠ 0 := fun h0 => hw2Impl (by rw [h0, map_zero])
  have a := h.add 1 (-1)
  simp only [add_neg_cancel, map_one, Valuation.map_neg, max_self, mul_one, Nat.cast_ofNat] at a
  rw [placeMaxPrimrecSucc.valueEqZero_1444 h] at a
  have wd : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact a) (placeMaxPrimrecSucc.oneMulMapOneLe h)
  have e : jjImpl D δ (-1) k = -δ (-1) * subringIdentity D k / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl), map_mul, Valuation.map_neg]
  calc w (δ (-1)) * w (subringIdentity D k) ≤ w 2 * w (subringIdentity D k) := mul_le_mul' wd le_rfl
    _ = w (subringIdentity D k) * w 2 := mul_comm _ _

theorem subLeSubringIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    {y k : F} (hy : y ≠ 0) (hk : k ≠ 0) : w (jjImpl D δ (-y) k - jjImpl D δ y k) ≤ w (subringIdentity D k) := by
  have a := mulLeSubringIdentity_16 D h hw2Impl (neg_ne_zero.2 one_ne_zero) hy hk
  rw [neg_one_mul] at a
  have e : jjImpl D δ (-y) k - jjImpl D δ y k =
      (jjImpl D δ (-y) k - jjImpl D δ (-1) k - jjImpl D δ y k) + jjImpl D δ (-1) k := by ring
  rw [e]
  exact w.map_add_le a (subringIdentityBound_26 D h hw2Impl hk)

theorem addLeSubringIdentity_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (jjImpl D δ x k + jjImpl D δ (1 / x) k) ≤ w (subringIdentity D k) := by
  have a := mulLeSubringIdentity_16 D h hw2Impl hx (one_div_ne_zero hx) hk
  rw [mul_one_div_cancel hx] at a
  have e : jjImpl D δ x k + jjImpl D δ (1 / x) k =
      jjImpl D δ 1 k - (jjImpl D δ 1 k - jjImpl D δ x k - jjImpl D δ (1 / x) k) := by ring
  rw [e]
  exact w.map_sub_le (subringIdentityBound_10 D h hw2Impl k) a

theorem subringIdentityIdentity_192 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) :
    (b 0 + b 1) / b 3 * subringIdentity D ((b 0 + b 1) / b 3) - (b 0 + b 1) / b 3 * subringIdentity D (-b 1 / b 3) =
      b 1 / b 3 * (b 0 / b 1 * subringIdentity D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  rw [neg_div, subringIdentityIdentity_78, placeMaxPrimrecSucc.subringIdentityIdentity_154 D hs0 h3,
    placeMaxPrimrecSucc.subringIdentityIdentity_154 D h1 h3, placeMaxPrimrecSucc.subringIdentityIdentity_154 D h0 h1]
  unfold subringIdentity
  rw [map_add]
  field_simp
  ring

theorem subringIdentityIdentity_124 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    (b 2 + b 3) / b 1 * subringIdentity D ((b 2 + b 3) / b 1) = -(b 0 / b 1 * subringIdentity D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1
  have e : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  rw [e, neg_div, subringIdentityIdentity_78, placeMaxPrimrecSucc.subringIdentityIdentity_154 D hs0 h1,
    placeMaxPrimrecSucc.subringIdentityIdentity_154 D h0 h1]
  unfold subringIdentity
  rw [map_add]
  field_simp
  ring

theorem addLeMax_39 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (degreeEqPow : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    w ((b 2 + b 3) / b 1 * jjImpl D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * nonnegativeMaxNonnegative D δ b / (b 1 / b 3)) ≤
      max (w ((b 2 + b 3) / b 1 * subringIdentity D ((b 2 + b 3) / b 1)))
        (w ((b 2 + b 3) / b 1) * w (subringIdentity D (b 1 / b 3))) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  have hAddEqLinearCombination_4 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have hB2 : (b 2 + b 3) / b 1 ≠ 0 := by rw [hAddEqLinearCombination_4]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have toFunFinsupp : -b 3 / b 1 = -(1 / (b 1 / b 3)) := by field_simp
  have eB : (b 0 + b 1) / b 3 = -(b 1 / b 3) * ((b 2 + b 3) / b 1) := by
    rw [hAddEqLinearCombination_4]; field_simp
  have hMulIdentity_353 : b 1 * nonnegativeMaxNonnegative D δ b / (b 1 / b 3) =
      -((b 2 + b 3) / b 1) * jjImpl D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold nonnegativeMaxNonnegative; rw [hAddEqLinearCombination_4]; field_simp
  have j1Impl := subLeSubringIdentity_9 D degreeEqPow hw2Impl (one_div_ne_zero hx) hB2
  have j2Impl := addLeSubringIdentity_3 D degreeEqPow hw2Impl hx hB2
  have hNegNeZeroIdentity_2 := mulLeSubringIdentity_9 D degreeEqPow hw2Impl (neg_ne_zero.2 hx) hB2 hx
  have hSymbol_39 := subLeSubringIdentity_9 D degreeEqPow hw2Impl hx hx
  have hself : jjImpl D δ (b 1 / b 3) (b 1 / b 3) = 0 := by
    unfold jjImpl; rw [placeMaxPrimrecSucc.symbolEqZero]; simp
  rw [hself, sub_zero] at hSymbol_39
  have hSymbol_54 : jjImpl D δ (b 1 / b 3) (-(b 1 / b 3)) = -jjImpl D δ (-(b 1 / b 3)) (b 1 / b 3) :=
    unfoldSymbolIdentityEq D δ _ _
  set M := max (w (subringIdentity D ((b 2 + b 3) / b 1))) (w (subringIdentity D (b 1 / b 3))) with hM
  have hsum' : w (jjImpl D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
      jjImpl D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) ≤ M := by
    rw [toFunFinsupp, eB]
    have e : jjImpl D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) +
        jjImpl D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) =
        (jjImpl D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) -
          jjImpl D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (jjImpl D δ (b 1 / b 3) ((b 2 + b 3) / b 1) + jjImpl D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (jjImpl D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) -
          jjImpl D δ (b 1 / b 3) (-(b 1 / b 3)) - jjImpl D δ (b 1 / b 3) ((b 2 + b 3) / b 1)) -
        jjImpl D δ (-(b 1 / b 3)) (b 1 / b 3) := by
      rw [hSymbol_54]; ring
    rw [e]
    refine w.map_sub_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
    · exact j1Impl.trans (le_max_left _ _)
    · exact j2Impl.trans (le_max_left _ _)
    · exact hNegNeZeroIdentity_2.trans (le_max_right _ _)
    · exact hSymbol_39.trans (le_max_right _ _)
  have e : (b 2 + b 3) / b 1 * jjImpl D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * nonnegativeMaxNonnegative D δ b / (b 1 / b 3) = (b 2 + b 3) / b 1 * (jjImpl D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
        jjImpl D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by
    rw [hMulIdentity_353]; ring
  rw [e, map_mul]
  rcases le_max_iff.1 hsum' with h | h
  · refine le_max_of_le_left ?_
    rw [map_mul]; exact mul_le_mul' le_rfl h
  · exact le_max_of_le_right (mul_le_mul' le_rfl h)

theorem powLeMax_28 {L artinLSeriesFilter f mu Θ H0 H2 J0Impl NumberFieldIsCMCondition TrdegOverCondition G CutOutInWeightContainsSpecial : Γ} (hL : L ≠ 0) (rEqZero : f ≠ 0)
    (hf1 : f < 1) (hT : artinLSeriesFilter < L) (hmuImpl : mu ≤ 1) (hMuNeZero : mu ≠ 0)
    (hG : (mu * G) ^ 2 = Θ * mu * L ^ 2)
    (hJ2 : NumberFieldIsCMCondition ≤ max (G ^ 2) (max (artinLSeriesFilter ^ 2) ((f * L) ^ 2)))
    (countInProof : f * L ^ 2 ≤ max H2 (max NumberFieldIsCMCondition (max (artinLSeriesFilter ^ 2) (max (f ^ 2 * L ^ 2)
      (max (f * L * artinLSeriesFilter) (L * artinLSeriesFilter))))))
    (hMaxBound_2 : TrdegOverCondition ≤ max (mu * f * L) (mu * artinLSeriesFilter)) (hJ0Impl : J0Impl ≤ max ((mu * G) ^ 2) (TrdegOverCondition ^ 2))
    (expSymElim : L * (mu * artinLSeriesFilter) ≤ max H0 (max J0Impl (max (TrdegOverCondition ^ 2) (max ((mu * f) ^ 2 * L ^ 2)
      (mu * f * L * TrdegOverCondition)))))
    (inlInr_2 : H0 ^ 7 ≤ CutOutInWeightContainsSpecial * (L ^ 2) ^ 7 * mu ^ 4) (N2 : mu ^ 4 * H2 ^ 7 ≤ CutOutInWeightContainsSpecial * (L ^ 2) ^ 7) :
    (mu * f) ^ 7 ≤ max CutOutInWeightContainsSpecial (Θ ^ 7) := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hPowNePowNeZero_7 : (L ^ 2) ^ 7 ≠ 0 := pow_ne_zero 7 hL2
  have hmf : mu * f ≤ f := mul_le_of_le_one_left' hmuImpl
  have hMulEqLtOfLeOfLt_2 : mu * f < 1 := lt_of_le_of_lt hmf hf1
  have hMaxIdentity_64 : mu * f ≤ Θ → (mu * f) ^ 7 ≤ max CutOutInWeightContainsSpecial (Θ ^ 7) := fun h =>
    le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)
  have hMulEqBy_232 : f * L ^ 2 ≤ G ^ 2 → mu * f ≤ Θ := by
    intro h
    have h' : (mu * f) * (mu * L ^ 2) ≤ Θ * (mu * L ^ 2) := by
      calc (mu * f) * (mu * L ^ 2) = mu ^ 2 * (f * L ^ 2) := by rw [sq mu]; ac_rfl
        _ ≤ mu ^ 2 * G ^ 2 := by gcongr
        _ = (mu * G) ^ 2 := (mul_pow mu G 2).symm
        _ = Θ * (mu * L ^ 2) := by rw [hG, mul_assoc]
    exact le_of_mul_le_mul_right h' (zero_lt_iff.2 (mul_ne_zero hMuNeZero hL2))
  have matrixMembership_3 : f * L ^ 2 ≤ H2 ∨ f * L ^ 2 ≤ G ^ 2 ∨ f * L ^ 2 ≤ L * artinLSeriesFilter := by
    have supportLeLog : f ^ 2 * L ^ 2 < f * L ^ 2 := by
      have : f ^ 2 < f := by
        calc f ^ 2 = f * f := sq f
          _ < f * 1 := mul_lt_mul_of_pos_left hf1 (zero_lt_iff.2 rEqZero)
          _ = f := mul_one f
      exact mul_lt_mul_of_pos_right this (zero_lt_iff.2 hL2)
    have hPowEqBy_556 : artinLSeriesFilter ^ 2 ≤ L * artinLSeriesFilter := by
      calc artinLSeriesFilter ^ 2 = artinLSeriesFilter * artinLSeriesFilter := sq artinLSeriesFilter
        _ ≤ L * artinLSeriesFilter := mul_le_mul' hT.le le_rfl
    have hMulEqBy_190 : f * L * artinLSeriesFilter ≤ L * artinLSeriesFilter := by
      rw [mul_assoc]; exact mul_le_of_le_one_left' hf1.le
    have key : f * L ^ 2 ≤ max (max H2 (max (G ^ 2) (L * artinLSeriesFilter))) (f ^ 2 * L ^ 2) := by
      refine countInProof.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJ2.trans (max_le ?_ (max_le ?_ ?_))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hPowEqBy_556))
        · rw [mul_pow]; exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hPowEqBy_556))
      · exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right hMulEqBy_190))
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    rcases le_max_iff.1 key with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · rcases le_max_iff.1 h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · exact absurd (lt_of_le_of_lt h supportLeLog) (lt_irrefl _)
  have withBotRecBotCoe : artinLSeriesFilter ≠ 0 →
      L * (mu * artinLSeriesFilter) ≤ max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)) := by
    intro hT0Impl
    have hMulLeT : mu * artinLSeriesFilter ≠ 0 := mul_ne_zero hMuNeZero hT0Impl
    have hMulNeMulNeZero_8 : L * (mu * artinLSeriesFilter) ≠ 0 := mul_ne_zero hL hMulLeT
    have b1Impl : (mu * artinLSeriesFilter) ^ 2 < L * (mu * artinLSeriesFilter) := by
      calc (mu * artinLSeriesFilter) ^ 2 = (mu * artinLSeriesFilter) * (mu * artinLSeriesFilter) := sq _
        _ < (mu * artinLSeriesFilter) * L := mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (mul_le_of_le_one_left' hmuImpl) hT) (zero_lt_iff.2 hMulLeT)
        _ = L * (mu * artinLSeriesFilter) := mul_comm _ _
    have b2Impl : mu * f * L * (mu * artinLSeriesFilter) < L * (mu * artinLSeriesFilter) := by
      calc mu * f * L * (mu * artinLSeriesFilter) = (mu * f) * (L * (mu * artinLSeriesFilter)) := by ac_rfl
        _ < 1 * (L * (mu * artinLSeriesFilter)) := mul_lt_mul_of_pos_right hMulEqLtOfLeOfLt_2 (zero_lt_iff.2 hMulNeMulNeZero_8)
        _ = L * (mu * artinLSeriesFilter) := one_mul _
    have hW : max ((mu * artinLSeriesFilter) ^ 2) (mu * f * L * (mu * artinLSeriesFilter)) < L * (mu * artinLSeriesFilter) := max_lt b1Impl b2Impl
    have sq1Impl : (mu * f * L) ^ 2 = (mu * f) ^ 2 * L ^ 2 := mul_pow _ _ 2
    have ptsEqSub : TrdegOverCondition ^ 2 ≤ max ((mu * f) ^ 2 * L ^ 2) ((mu * artinLSeriesFilter) ^ 2) := by
      rw [← sq1Impl]; exact powLeMax_61 hMaxBound_2
    have matrixInProof_243 : mu * f * L * TrdegOverCondition ≤ max ((mu * f) ^ 2 * L ^ 2) (mu * f * L * (mu * artinLSeriesFilter)) := by
      rcases le_max_iff.1 hMaxBound_2 with h | h
      · refine le_max_of_le_left ?_
        calc mu * f * L * TrdegOverCondition ≤ mu * f * L * (mu * f * L) := mul_le_mul' le_rfl h
          _ = (mu * f * L) ^ 2 := (sq _).symm
          _ = _ := sq1Impl
      · exact le_max_of_le_right (mul_le_mul' le_rfl h)
    have key : L * (mu * artinLSeriesFilter) ≤ max (max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)))
        (max ((mu * artinLSeriesFilter) ^ 2) (mu * f * L * (mu * artinLSeriesFilter))) := by
      refine expSymElim.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJ0Impl.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · refine ptsEqSub.trans (max_le ?_ ?_)
          · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
          · exact le_max_of_le_right (le_max_left _ _)
      · refine ptsEqSub.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      · refine matrixInProof_243.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_right _ _)
    rcases le_max_iff.1 key with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hW) (lt_irrefl _)
  rcases matrixMembership_3 with h | h | h
  · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ CutOutInWeightContainsSpecial * (L ^ 2) ^ 7 := by
      calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L ^ 2)) ^ 7 := by rw [← mul_pow, mul_assoc]
        _ ≤ (mu * H2) ^ 7 := by gcongr
        _ = mu ^ 3 * (mu ^ 4 * H2 ^ 7) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ 1 * (CutOutInWeightContainsSpecial * (L ^ 2) ^ 7) := mul_le_mul' (pow_le_one₀ zero_le hmuImpl) N2
        _ = CutOutInWeightContainsSpecial * (L ^ 2) ^ 7 := one_mul _
    exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 hPowNePowNeZero_7)) (le_max_left _ _)
  · exact hMaxIdentity_64 (hMulEqBy_232 h)
  · have hFLNePolynomial : f * L ≤ artinLSeriesFilter := by
      have : (f * L) * L ≤ artinLSeriesFilter * L := by
        calc (f * L) * L = f * L ^ 2 := by rw [sq L, mul_assoc]
          _ ≤ L * artinLSeriesFilter := h
          _ = artinLSeriesFilter * L := mul_comm _ _
      exact le_of_mul_le_mul_right this (zero_lt_iff.2 hL)
    have hT0Impl : artinLSeriesFilter ≠ 0 := fun h0 => by
      rw [h0] at hFLNePolynomial
      exact mul_ne_zero rEqZero hL (le_antisymm hFLNePolynomial zero_le)
    rcases le_max_iff.1 (withBotRecBotCoe hT0Impl) with h' | h'
    · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ CutOutInWeightContainsSpecial * (L ^ 2) ^ 7 := by
        calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L) * L) ^ 7 := by
              rw [← mul_pow]; congr 1; rw [sq L]; ac_rfl
          _ ≤ (L * (mu * artinLSeriesFilter)) ^ 7 := by
              apply pow_le_pow_left₀ zero_le
              calc mu * (f * L) * L ≤ mu * artinLSeriesFilter * L := by gcongr
                _ = L * (mu * artinLSeriesFilter) := by ac_rfl
          _ ≤ H0 ^ 7 := pow_le_pow_left₀ zero_le h' 7
          _ ≤ CutOutInWeightContainsSpecial * (L ^ 2) ^ 7 * mu ^ 4 := inlInr_2
          _ ≤ CutOutInWeightContainsSpecial * (L ^ 2) ^ 7 := mul_le_of_le_one_right' (pow_le_one₀ zero_le hmuImpl)
      exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 hPowNePowNeZero_7)) (le_max_left _ _)
    · rcases le_max_iff.1 h' with h'' | h''
      · refine hMaxIdentity_64 ?_
        have h3 : artinLSeriesFilter * (mu * L) ≤ (Θ * L) * (mu * L) := by
          calc artinLSeriesFilter * (mu * L) = L * (mu * artinLSeriesFilter) := by ac_rfl
            _ ≤ (mu * G) ^ 2 := h''
            _ = (Θ * L) * (mu * L) := by rw [hG, sq           L]; ac_rfl
        have hTvImpl : artinLSeriesFilter ≤ Θ * L :=
          le_of_mul_le_mul_right h3 (zero_lt_iff.2 (mul_ne_zero hMuNeZero hL))
        have hf : f ≤ Θ := le_of_mul_le_mul_right (hFLNePolynomial.trans hTvImpl) (zero_lt_iff.2 hL)
        exact hmf.trans hf
      · exfalso
        have h4 : (mu * f) ^ 2 * L ^ 2 < L * (mu * artinLSeriesFilter) := by
          calc (mu * f) ^ 2 * L ^ 2 = (mu * f) * (L * (mu * (f * L))) := by
                rw [sq (mu * f), sq L]; ac_rfl
            _ ≤ (mu * f) * (L * (mu * artinLSeriesFilter)) := by gcongr
            _ < 1 * (L * (mu * artinLSeriesFilter)) := mul_lt_mul_of_pos_right hMulEqLtOfLeOfLt_2
                (zero_lt_iff.2 (mul_ne_zero hL (mul_ne_zero hMuNeZero hT0Impl)))
            _ = L * (mu * artinLSeriesFilter) := one_mul _
        exact absurd (lt_of_le_of_lt h'' h4) (lt_irrefl _)

theorem powLeMax_50 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (degreeEqPow : IsHomogeneousSubalgebraCondition 2 w δ) (frob : BoundMaxOfFnData w δ q) (hw2Impl : w 2 ≠ 0)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) (h13 : w (b 1) ≤ w (b 3)) (hc : w (b 0 + b 1) < w (b 1))
    {L Θ CutOutInWeightContainsSpecial : Γ} (hL : w (subringIdentity D (b 1 / b 3)) = L) (hL0Impl : L ≠ 0)
    (hT : w (subringIdentity D (b 0 / b 1)) < L)
    (h5 : w (b 1 * nonnegativeMaxNonnegative D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3))
    (inlInr_2 : w (gam_3 D δ q b) ^ 7 ≤ CutOutInWeightContainsSpecial * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4)
    (N2 : w (b 1 / b 3) ^ 4 * w (gam_3 D δ q (existsFrameFlat b)) ^ 7 ≤ CutOutInWeightContainsSpecial * (L ^ 2) ^ 7) :
    w ((b 0 + b 1) / b 3) ^ 7 ≤ max CutOutInWeightContainsSpecial (Θ ^ 7) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have hPermIdentity : w (b 0) = w (b 1) := mapAddOfDistinctValAbsurdEq w hc
  have hAddEqLinearCombination_4 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have p1 : 0 < w (b 1) := (Valuation.pos_iff w).2 h1
  have p3Impl : 0 < w (b 3) := (Valuation.pos_iff w).2 h3
  have hMapDivIdentity_6 : w (b 0 / b 1) = 1 := by rw [map_div₀, hPermIdentity, div_self p1.ne']
  have hmuImpl : w (b 1 / b 3) ≤ 1 := by rw [map_div₀, div_le_one₀ p3Impl]; exact h13
  have hMuNeZero : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero h1 h3)
  have rEqZero : w ((b 0 + b 1) / b 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs0 h1)
  have hf1 : w ((b 0 + b 1) / b 1) < 1 := by rw [map_div₀, div_lt_one₀ p1]; exact hc
  have eB : (b 0 + b 1) / b 3 = b 1 / b 3 * ((b 0 + b 1) / b 1) := by field_simp
  have hToOverEqSpecIdentity_2 : w ((b 0 + b 1) / b 3) = w (b 1 / b 3) * w ((b 0 + b 1) / b 1) := by rw [eB, map_mul]
  have hAlgebraMapNeZero : lam D b ≠ 0 := fun h => hL0Impl (by rw [← hL]; show w (lam D b) = 0; rw [h, map_zero])
  have hDLeG : b 1 * nonnegativeMaxNonnegative D δ b = b 1 / b 3 * (b 1 * nonnegativeMaxNonnegative D δ b / (b 1 / b 3)) := by
    rw [mul_div_cancel₀ _ (div_ne_zero h1 h3)]
  have hMulEqLam_2 : b 1 * nonnegativeMaxNonnegative D δ b = b 1 * nonnegativeMaxNonnegative D δ b / lam D b * lam D b := by
    rw [div_mul_cancel₀ _ hAlgebraMapNeZero]
  have hG : (w (b 1 / b 3) * w (b 1 * nonnegativeMaxNonnegative D δ b / (b 1 / b 3))) ^ 2 =
      Θ * w (b 1 / b 3) * L ^ 2 := by
    rw [← map_mul, ← hDLeG, hMulEqLam_2, map_mul, mul_pow, h5]
    show Θ * w (b 1 / b 3) * w (subringIdentity D (b 1 / b 3)) ^ 2 = _
    rw [hL]
  have hMulIdentity_353 : b 1 * nonnegativeMaxNonnegative D δ b = (b 0 + b 1) / b 3 * jjImpl D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold nonnegativeMaxNonnegative; field_simp
  have hB0 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 h3
  have hU0Impl : -b 1 / b 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hAddEqBy_115 : w ((b 0 + b 1) / b 3) < 1 := by
    rw [hToOverEqSpecIdentity_2]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hmuImpl) hf1
  have hAddIdentity_375 : w (1 + (b 0 + b 1) / b 3) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 0 + b 1) / b 3) (by rw [map_one]; exact hAddEqBy_115)).trans
      (map_one w)
  have hAddDistinct_14 : 1 + (b 0 + b 1) / b 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hAddIdentity_375; exact zero_ne_one hAddIdentity_375
  have hSubringIdentityIdentity_24 : subringIdentity D (-b 1 / b 3) = subringIdentity D (b 1 / b 3) := by rw [neg_div, subringIdentityIdentity_78]
  have hSubringIdentityIdentity_49 : w (subringIdentity D (-b 1 / b 3)) = L := by rw [hSubringIdentityIdentity_24, hL]
  have subalgebraInProof_4 := gamEqSubringIdentity_5 D δ q b (a0 := b 0) (a1 := b 1) (a3 := b 3) rfl rfl rfl hU0Impl hB0 hAddDistinct_14
  have key0Impl := subringIdentityIdentity_192 D hb hs0
  have hq0Impl : w (q (-b 1 / b 3) / (-b 1 / b 3) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      hU0Impl)))]
    exact frob.bound _
  have hMaxBound_2 : w ((b 0 + b 1) / b 3 * subringIdentity D ((b 0 + b 1) / b 3)) ≤
      max (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L) (w (b 1 / b 3) * w (subringIdentity D (b 0 / b 1))) := by
    have e : (b 0 + b 1) / b 3 * subringIdentity D ((b 0 + b 1) / b 3) = (b 0 + b 1) / b 3 * subringIdentity D (-b 1 / b 3) +
        b 1 / b 3 * (b 0 / b 1 * subringIdentity D (b 0 / b 1)) := by rw [← key0Impl]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [map_mul, hToOverEqSpecIdentity_2, hSubringIdentityIdentity_49]
    · rw [map_mul, map_mul, hMapDivIdentity_6, one_mul]
  have hJ0Impl : w ((b 0 + b 1) / b 3 * jjImpl D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2 ≤
      max ((w (b 1 / b 3) * w (b 1 * nonnegativeMaxNonnegative D δ b / (b 1 / b 3))) ^ 2)
        (w ((b 0 + b 1) / b 3 * subringIdentity D ((b 0 + b 1) / b 3)) ^ 2) := by
    refine powLeMax_61 ?_
    have j := subLeSubringIdentity_9 D degreeEqPow hw2Impl (div_ne_zero h1 h3) hB0
    have e : (b 0 + b 1) / b 3 * jjImpl D δ (-b 1 / b 3) ((b 0 + b 1) / b 3) =
        b 1 * nonnegativeMaxNonnegative D δ b + (b 0 + b 1) / b 3 * (jjImpl D δ (-(b 1 / b 3)) ((b 0 + b 1) / b 3) -
          jjImpl D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by rw [hMulIdentity_353, neg_div]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [← map_mul, ← hDLeG]
    · rw [map_mul, map_mul]; exact mul_le_mul' le_rfl j
  have expSymElim : L * (w (b 1 / b 3) * w (subringIdentity D (b 0 / b 1))) ≤
      max (w (gam_3 D δ q b))
        (max (w ((b 0 + b 1) / b 3 * jjImpl D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
        (max (w ((b 0 + b 1) / b 3 * subringIdentity D ((b 0 + b 1) / b 3)) ^ 2)
        (max ((w (b 1 / b 3) * w ((b 0 + b 1) / b 1)) ^ 2 * L ^ 2)
          (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L *
            w ((b 0 + b 1) / b 3 * subringIdentity D ((b 0 + b 1) / b 3)))))) := by
    have hX : L * (w (b 1 / b 3) * w (subringIdentity D (b 0 / b 1))) =
        w (subringIdentity D (-b 1 / b 3) * (b 1 / b 3 * (b 0 / b 1 * subringIdentity D (b 0 / b 1)))) := by
      rw [map_mul, map_mul, map_mul, hMapDivIdentity_6, one_mul, hSubringIdentityIdentity_49]
    rw [hX]
    refine mBound_30 w (E := gam_3 D δ q b * (1 + (b 0 + b 1) / b 3) ^ 2)
      (A1 := ((b 0 + b 1) / b 3 * jjImpl D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
      (A2 := q (-b 1 / b 3) / (-b 1 / b 3) ^ 2 * ((b 0 + b 1) / b 3 * subringIdentity D ((b 0 + b 1) / b 3)) ^ 2)
      (BallEncardCondition := q ((b 0 + b 1) / b 3) * subringIdentity D (-b 1 / b 3) ^ 2)
      (BallSigCondition := (b 0 + b 1) / b 3 * subringIdentity D (-b 1 / b 3) * ((b 0 + b 1) / b 3 * subringIdentity D ((b 0 + b 1) / b 3)))
      (BallDifferentiableOnCondition := 0) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [subalgebraInProof_4, ← key0Impl]; ring
    · rw [map_mul, map_pow, hAddIdentity_375, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w ((b 0 + b 1) / b 3 * subringIdentity D ((b 0 + b 1) / b 3)) ^ 2 := mul_le_mul' hq0Impl le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, hSubringIdentityIdentity_49]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [hToOverEqSpecIdentity_2]
    · rw [map_mul w ((b 0 + b 1) / b 3 * subringIdentity D (-b 1 / b 3)),
        map_mul w ((b 0 + b 1) / b 3) (subringIdentity D (-b 1 / b 3)), hToOverEqSpecIdentity_2, hSubringIdentityIdentity_49]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · rw [map_zero]; exact zero_le
  have hB2 : (b 2 + b 3) / b 1 ≠ 0 := by rw [hAddEqLinearCombination_4]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have hU2Impl : -b 3 / b 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h3) h1
  have hAddIdentity_225 : w ((b 2 + b 3) / b 1) = w ((b 0 + b 1) / b 1) := by
    rw [hAddEqLinearCombination_4, neg_div, Valuation.map_neg]
  have hAddIdentity_239 : w (1 + (b 2 + b 3) / b 1) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 2 + b 3) / b 1)
      (by rw [map_one, hAddIdentity_225]; exact hf1)).trans
      (map_one w)
  have hAddDistinct_16 : 1 + (b 2 + b 3) / b 1 ≠ 0 := fun h => by
    rw [h, map_zero] at hAddIdentity_239; exact zero_ne_one hAddIdentity_239
  have hSubringIdentityIdentity_32 : subringIdentity D (-b 3 / b 1) = -subringIdentity D (b 1 / b 3) := by
    rw [neg_div, subringIdentityIdentity_78, placeMaxPrimrecSucc.subringIdentityIdentity_154 D h3 h1,
      placeMaxPrimrecSucc.subringIdentityIdentity_154 D h1 h3]
    ring
  have hSubringIdentityEqValuation_2 : w (subringIdentity D (-b 3 / b 1)) = L := by rw [hSubringIdentityIdentity_32, Valuation.map_neg, hL]
  have E2 := gamEqSubringIdentity_5 D δ q (existsFrameFlat b) (a0 := b 2) (a1 := b 3) (a3 := b 1) rfl rfl rfl hU2Impl
    hB2 hAddDistinct_16
  have key2Impl := subringIdentityIdentity_124 D hb hs0 hsum
  have hSubringIdentityIdentity_42 : w ((b 2 + b 3) / b 1 * subringIdentity D ((b 2 + b 3) / b 1)) = w (subringIdentity D (b 0 / b 1)) := by
    rw [key2Impl, Valuation.map_neg, map_mul, hMapDivIdentity_6, one_mul]
  have hq2Impl : w (q (-b 3 / b 1) / (-b 3 / b 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      hU2Impl)))]
    exact frob.bound _
  have hJ2 : w ((b 2 + b 3) / b 1 * jjImpl D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2 ≤
      max (w (b 1 * nonnegativeMaxNonnegative D δ b / (b 1 / b 3)) ^ 2)
        (max (w (subringIdentity D (b 0 / b 1)) ^ 2) ((w ((b 0 + b 1) / b 1) * L) ^ 2)) := by
    have j := addLeMax_39 D degreeEqPow hw2Impl hb hs0 hsum
    rw [hSubringIdentityIdentity_42, hAddIdentity_225, hL] at j
    have j' : w ((b 2 + b 3) / b 1 * jjImpl D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ≤
        max (w (b 1 * nonnegativeMaxNonnegative D δ b / (b 1 / b 3)))
          (max (w (subringIdentity D (b 0 / b 1))) (w ((b 0 + b 1) / b 1) * L)) := by
      have e : (b 2 + b 3) / b 1 * jjImpl D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) =
          b 1 * nonnegativeMaxNonnegative D δ b / (b 1 / b 3) + ((b 2 + b 3) / b 1 * jjImpl D δ (-b 3 / b 1)
            ((b 2 + b 3) / b 1) - b 1 * nonnegativeMaxNonnegative D δ b / (b 1 / b 3)) := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le_max le_rfl j)
    refine (powLeMax_61 j').trans (max_le_max le_rfl (powLeMax_61 le_rfl))
  have countInProof : w ((b 0 + b 1) / b 1) * L ^ 2 ≤
      max (w (gam_3 D δ q (existsFrameFlat b))) (max (w ((b 2 + b 3) / b 1 * jjImpl D δ (-b 3 / b 1)
        ((b 2 + b 3) / b 1)) ^ 2) (max (w (subringIdentity D (b 0 / b 1)) ^ 2)
        (max (w ((b 0 + b 1) / b 1) ^ 2 * L ^ 2)
          (max (w ((b 0 + b 1) / b 1) * L * w (subringIdentity D (b 0 / b 1)))
            (L * w (subringIdentity D (b 0 / b 1))))))) := by
    have hX : w ((b 0 + b 1) / b 1) * L ^ 2 =
        w (-((b 2 + b 3) / b 1 * subringIdentity D (-b 3 / b 1) ^ 2)) := by
      rw [Valuation.map_neg, map_mul, map_pow, hAddIdentity_225, hSubringIdentityEqValuation_2]
    rw [hX]
    refine mBound_30 w (E := gam_3 D δ q (existsFrameFlat b) * (1 + (b 2 + b 3) / b 1) ^ 2)
      (A1 := ((b 2 + b 3) / b 1 * jjImpl D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2)
      (A2 := q (-b 3 / b 1) / (-b 3 / b 1) ^ 2 * ((b 2 + b 3) / b 1 * subringIdentity D ((b 2 + b 3) / b 1)) ^ 2)
      (BallEncardCondition := q ((b 2 + b 3) / b 1) * subringIdentity D (-b 3 / b 1) ^ 2)
      (BallSigCondition := (b 2 + b 3) / b 1 * subringIdentity D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * subringIdentity D ((b 2 + b 3) / b 1)))
      (BallDifferentiableOnCondition := subringIdentity D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * subringIdentity D ((b 2 + b 3) / b 1))) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [E2]; ring
    · rw [map_mul, map_pow, hAddIdentity_239, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow, hSubringIdentityIdentity_42]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w (subringIdentity D (b 0 / b 1)) ^ 2 := mul_le_mul' hq2Impl le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, hSubringIdentityEqValuation_2]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [hAddIdentity_225]
    · rw [map_mul w ((b 2 + b 3) / b 1 * subringIdentity D (-b 3 / b 1)),
        map_mul w ((b 2 + b 3) / b 1) (subringIdentity D (-b 3 / b 1)), hAddIdentity_225, hSubringIdentityEqValuation_2, hSubringIdentityIdentity_42]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    · rw [map_mul, hSubringIdentityEqValuation_2, hSubringIdentityIdentity_42]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
  rw [hToOverEqSpecIdentity_2]
  exact powLeMax_28 hL0Impl rEqZero hf1 hT hmuImpl hMuNeZero hG hJ2 countInProof hMaxBound_2 hJ0Impl expSymElim inlInr_2 N2

theorem maxIdentity_81 : placeMax → submonoidEnd_2 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), PermArithmeticCondition D w δ q u L Θ → ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (b 3) = maxCoordinateValuation w b →
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hN := lamEqMul_5 hG K F D u hu w δ q L Θ h
  obtain ⟨h2, degreeEqPow, frob, low, hnuImpl, hnn, basisInProof_18, hL0Impl, -, hCardLeR, -, -, -⟩ := h
  have ofNatCond_2 := (hN.2 b hb h3).2
  obtain ⟨π, hs⟩ : ∃ π : Perm (Fin 4), sumIdentityUnfoldEq w u = u ∘ π :=
    ⟨_, placeMaxPrimrecSucc.swapIdentity_10 w u⟩
  have hsn : ∀ i, sumIdentityUnfoldEq w u i ≠ 0 := fun i => by rw [hs]; exact hu.ne _
  have hslImpl := placeMaxPrimrecSucc.unfoldPermLe w u
  have hac : existsFrameFlat (sumIdentityUnfoldEq w u) = u ∘ ⇑(π * (swap 0 2 * swap 1 3 : Perm (Fin 4))) := by
    rw [placeMaxPrimrecSucc.swapIdentity_23, hs, Perm.coe_mul]; rfl
  have haaImpl : existsFrameFlat (existsFrameFlat (sumIdentityUnfoldEq w u)) = sumIdentityUnfoldEq w u := by funext i; fin_cases i <;> rfl
  obtain ⟨σ, σ', hTIdentity_2, hPerm_5, h01Impl, h23, hlam, nonnegativeInProof_10⟩ : ∃ σ σ' : Perm (Fin 4), b = u ∘ σ ∧
      existsFrameFlat b = u ∘ σ' ∧ w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (lam D b) = L ∧
      Arithmetic.LevelSeven.pairedWronskianRatio D w b = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    simp at hb
    rcases hb with rfl | rfl
    · exact ⟨π, _, hs, hac, hslImpl.1, hslImpl.2, basisInProof_18, placeMaxPrimrecSucc.arithmeticIdentity_39 D w hu.ne⟩
    · refine ⟨_, π, hac, by rw [haaImpl, hs], hslImpl.2, hslImpl.1, ?_, ?_⟩
      · rw [placeMaxPrimrecSucc.lamIdentity_108 D hsn, Valuation.map_neg, basisInProof_18]
      · rw [placeMaxPrimrecSucc.arithmeticIdentity_9, placeMaxPrimrecSucc.arithmeticIdentity_39 D w hu.ne]
  have hSb : Arithmetic.LevelSeven.SubMatrixRelEqCases D b := by rw [hTIdentity_2]; exact placeMaxPrimrecSucc.arithmeticLevelSeven_22 hu σ
  have complexInProof_10 : ∀ i, b i ≠ 0 := hSb.ne
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by have := hSb.eq; rwa [Fin.sum_univ_four] at this
  have h13 : w (b 1) ≤ w (b 3) := by rw [h3]; exact placeMaxPrimrecSucc.leSupMemUnivLe_18 w b 1
  by_cases hc : w (b 0 + b 1) < w (b 1)
  swap
  · rw [if_neg hc] at ofNatCond_2
    have hle : w ((b 0 + b 1) / b 3) ≤ Θ := by
      rw [← ofNatCond_2, map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right ((w.map_add _ _).trans (max_le h01Impl le_rfl)) zero_le
    exact (pow_le_pow_left₀ zero_le hle 7).trans (le_max_right _ _)
  rw [if_pos hc] at ofNatCond_2
  have b0Impl := complexInProof_10 0; have b1Impl := complexInProof_10 1; have b2Impl := complexInProof_10 2; have b3Impl := complexInProof_10 3
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 memComplSingletonIff
  have hs0 : b 0 + b 1 ≠ 0 := hSb.off 0 1 (by decide)
  have hR : ∀ σ : Perm (Fin 4), Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ σ) = Arithmetic.LevelSeven.dEqAdd D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 degreeEqPow frob).2.1
  have hLowIdentity_10 : SubmoduleCondition D w δ q b := by rw [hTIdentity_2]; exact placeMaxPrimrecSucc.submoduleCondition_61 hR low σ
  have hDetFinThree_9 : Arithmetic.LevelSeven.maxWronskianRatio D w b = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    rw [hTIdentity_2]; exact placeMaxPrimrecSucc.arithmeticIdentity_60 D w u σ
  have hArithmeticIdentity_37 : Arithmetic.LevelSeven.maxWronskianRatio D w (existsFrameFlat b) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    rw [hPerm_5]; exact placeMaxPrimrecSucc.arithmeticIdentity_60 D w u σ'
  have univIdentityBound : Arithmetic.LevelSeven.pairedWronskianRatio D w b < Arithmetic.LevelSeven.maxWronskianRatio D w b := by rw [nonnegativeInProof_10, hDetFinThree_9]; exact hnn
  have hPermIdentity : w (b 0) = w (b 1) := mapAddOfDistinctValAbsurdEq w hc
  have hMapDivIdentity_6 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, hPermIdentity, div_self ((Valuation.ne_zero_iff w).2 b1Impl)]
  have hSymbol_11 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, hPermIdentity, div_self ((Valuation.ne_zero_iff w).2 b1Impl)]
  have hmuImpl : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 b3Impl)]; exact h13
  have hsbImpl : sumIdentityUnfoldEq w b = b := by
    unfold sumIdentityUnfoldEq; simp [not_lt.2 h01Impl, not_lt.2 h23]
  have hT : w (subringIdentity D (b 0 / b 1)) < L := by
    have hTi := (hG.1.2.2.2.2.2 K F D b hSb w δ q h2 degreeEqPow frob hLowIdentity_10 univIdentityBound).1
    have hH := (subringIdentityEqLam hG K F D b hSb w δ q h2 degreeEqPow frob hLowIdentity_10 univIdentityBound).2.2.1
    rw [hH, hsbImpl, hlam, placeMaxPrimrecSucc.unfoldMaxEqRightEq_2 w h01Impl h23 h3] at hTi
    have hpp : Arithmetic.LevelSeven.pp D w b 0 1 =
        w (b 0 / b 1 * (b 1 / b 3) ^ 2 * subringIdentity D (b 0 / b 1) ^ 7) := by
      unfold Arithmetic.LevelSeven.pp
      rw [← h3, ← map_pow w (b 3) 2, ← map_div₀]
      congr 1
      field_simp
    have hlt : Arithmetic.LevelSeven.pp D w b 0 1 < w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) :=
      lt_of_le_of_lt (le_max_left _ _) hTi
    rw [hpp] at hlt
    simp only [map_mul, map_pow, hMapDivIdentity_6, one_mul] at hlt
    by_contra hgeImpl
    rw [not_lt] at hgeImpl
    have hle : w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤
        w (b 1 / b 3) ^ 2 * w (subringIdentity D (b 0 / b 1)) ^ 7 := by
      calc w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤ w (b 1 / b 3) ^ 2 * (1 * L ^ 7) := by
            gcongr
        _ = w (b 1 / b 3) ^ 2 * L ^ 7 := by rw [one_mul]
        _ ≤ w (b 1 / b 3) ^ 2 * w (subringIdentity D (b 0 / b 1)) ^ 7 := by gcongr
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  have hAddEqLinearCombination_4 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have epsInProof_12 : w (b 2) = w (b 3) := mapAddOfDistinctValAbsurdEq w (a := b 2) (b := b 3)
    (by rw [hAddEqLinearCombination_4, Valuation.map_neg]; exact lt_of_lt_of_le hc h13)
  have hAddIdentity_179 : w (b 2 / b 3) = 1 := by
    rw [map_div₀, epsInProof_12, div_self ((Valuation.ne_zero_iff w).2 b3Impl)]
  have hSymbol_50 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, epsInProof_12, div_self ((Valuation.ne_zero_iff w).2 b3Impl)]
  have existsBallG : CondSuccCondition D w b := ⟨univIdentityBound, hc, lt_of_lt_of_le hc h13⟩
  have hByIdentity_137 : CondSuccCondition D w (existsFrameFlat b) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [placeMaxPrimrecSucc.arithmeticIdentity_9, hArithmeticIdentity_37, nonnegativeInProof_10]; exact hnn
    · show w (b 2 + b 3) < w (b 3)
      rw [hAddEqLinearCombination_4, Valuation.map_neg]; exact lt_of_lt_of_le hc h13
    · show w (b 2 + b 3) < w (b 1)
      rw [hAddEqLinearCombination_4, Valuation.map_neg]; exact hc
  have hK : w 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [hCardLeR]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have valueEqZero_27 : w ((∏ i, b i) ^ 2 * (gam_3 D δ q b / b 0) ^ 7 / b 0) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hnuImpl σ (gam_3 D δ q b / b 0)
    rw [← hTIdentity_2, hK] at n
    have n' : w ((∏ i, b i) ^ 2 * (gam_3 D δ q b / b 0) ^ 7 / b 0) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := n (Or.inl ⟨existsBallG, rfl⟩)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have Vright : w ((b 2 * b 3 * b 0 * b 1) ^ 2 * (gam_3 D δ q (existsFrameFlat b) / b 2) ^ 7 / b 2) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hnuImpl σ' (gam_3 D δ q (existsFrameFlat b) / existsFrameFlat b 0)
    rw [← hPerm_5, hK] at n
    have n' := n (Or.inl ⟨hByIdentity_137, rfl⟩)
    have hp : (∏ i, existsFrameFlat b i) = b 2 * b 3 * b 0 * b 1 := by rw [Fin.prod_univ_four]; rfl
    unfold isUnitIffEval at n'
    rw [hp] at n'
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have inlInr_2 : w (gam_3 D δ q b) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4 := by
    have mvPolynomialInProof_12 : gam_3 D δ q b ^ 7 * ((b 1 / b 0) ^ 6 * (b 2 / b 3) ^ 2) =
        (∏ i, b i) ^ 2 * (gam_3 D δ q b / b 0) ^ 7 / b 0 * (b 1 / b 3) ^ 4 := by
      rw [Fin.prod_univ_four]; field_simp
    have := congrArg w mvPolynomialInProof_12
    simp only [map_mul, map_pow, hSymbol_11, hAddIdentity_179, one_pow, mul_one] at this
    rw [this]; exact mul_le_mul' valueEqZero_27 le_rfl
  have N2 : w (b 1 / b 3) ^ 4 * w (gam_3 D δ q (existsFrameFlat b)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have mvPolynomialInProof_12 : (b 1 / b 3) ^ 4 * gam_3 D δ q (existsFrameFlat b) ^ 7 * ((b 0 / b 1) ^ 2 * (b 3 / b 2) ^ 6) =
        (b 2 * b 3 * b 0 * b 1) ^ 2 * (gam_3 D δ q (existsFrameFlat b) / b 2) ^ 7 / b 2 := by
      field_simp
    have := congrArg w mvPolynomialInProof_12
    simp only [map_mul, map_pow, hMapDivIdentity_6, hSymbol_50, one_pow, mul_one] at this
    rw [this]; exact Vright
  exact powLeMax_50 D degreeEqPow frob hw2Impl complexInProof_10 hsum hs0 h13 hc hlam hL0Impl hT ofNatCond_2 inlInr_2 N2

theorem unfoldEquivLe {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((sumIdentityUnfoldEq w v 0 = v 0 ∧ sumIdentityUnfoldEq w v 1 = v 1) ∨ (sumIdentityUnfoldEq w v 0 = v 1 ∧ sumIdentityUnfoldEq w v 1 = v 0)) ∧
    ((sumIdentityUnfoldEq w v 2 = v 2 ∧ sumIdentityUnfoldEq w v 3 = v 3) ∨ (sumIdentityUnfoldEq w v 2 = v 3 ∧ sumIdentityUnfoldEq w v 3 = v 2)) ∧
    w (sumIdentityUnfoldEq w v 0) ≤ w (sumIdentityUnfoldEq w v 1) ∧ w (sumIdentityUnfoldEq w v 2) ≤ w (sumIdentityUnfoldEq w v 3) := by
  unfold sumIdentityUnfoldEq
  by_cases h1 : w (v 1) < w (v 0) <;> by_cases h3 : w (v 3) < w (v 2) <;>
    simp [h1, h3, Function.comp, Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact le_of_lt h3 | exact not_lt.1 h1 | exact not_lt.1 h3 |
      exact ⟨le_of_lt h1, le_of_lt h3⟩ | exact ⟨not_lt.1 h1, le_of_lt h3⟩ |
      exact ⟨le_of_lt h1, not_lt.1 h3⟩ | exact ⟨not_lt.1 h1, not_lt.1 h3⟩

theorem powBoundInProof_1713 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h01Impl : w (s 0) ≤ w (s 1)) (hNeInProof : ∀ i, s i ≠ 0)
    (hL : w (lam D s) ≠ 0) (hT : w (subringIdentity D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)) :
    w (s 0 / s 1 * tA D s ^ 7) ≤ w (s 1 / s 3) ^ 7 := by
  have h1 : w (s 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hNeInProof 1)
  have hL0Impl : 0 < w (lam D s) := zero_lt_iff.2 hL
  have hr : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ h01Impl zero_le'
  have ht : w (tA D s) ≤ w (s 1 / s 3) := by
    unfold tA; rw [map_div₀]; exact div_le_of_le_mul₀ zero_le' zero_le' hT
  rw [map_mul, map_pow]
  calc w (s 0 / s 1) * w (tA D s) ^ 7 ≤ 1 * w (s 1 / s 3) ^ 7 :=
        mul_le_mul' hr (pow_le_pow_left₀ zero_le' ht 7)
    _ = w (s 1 / s 3) ^ 7 := one_mul _


theorem arithmeticLevelSeven_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D v) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (v ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ v]; exact hvImpl.eq
  ne i := hvImpl.ne (σ i)
  off i j hij := hvImpl.off (σ i) (σ j) (fun h => hij (σ.injective h))
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hvImpl.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem unfoldLeAntisymmEq_8 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (v ∘ σ) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem subringIdentityIdentity_97 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  unfold subringIdentity
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem unfoldInvDivEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  rw [h, subringIdentityIdentity_97, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg,
    mul_comm (v j) (v i)]

theorem unfoldEqInProof_53 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ σ) i j = pp D w v (σ i) (σ j) := by
  unfold pp
  rw [unfoldLeAntisymmEq_8]
  rfl

theorem arithmeticIdentity_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (v ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w v := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [unfoldEqInProof_53]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem existsPerm_3 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ π : Perm (Fin 4), sumIdentityUnfoldEq w v = v ∘ π ∧ ((π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0)) ∧
      ((π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) := by
  unfold sumIdentityUnfoldEq
  split_ifs
  · exact ⟨swap 0 1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨swap 0 1 * 1, rfl, by decide, by decide⟩
  · exact ⟨1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨1 * 1, rfl, by decide, by decide⟩


theorem subringIdentityIdentity_107 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x * y) = subringIdentity D x + subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_89 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : x * subringIdentity D x = D x := by
  unfold subringIdentity
  exact mul_div_cancel₀ _ hx

theorem subringIdentityLeMax_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s)
    (h23 : w (s 2) = w (s 3)) :
    w (subringIdentity D (s 0 / s 3)) ≤ max (w (subringIdentity D (s 0 / s 1))) (w (subringIdentity D (s 1 / s 3))) ∧
    w (subringIdentity D (s 2 / s 3)) ≤ max (w (s 0 / s 3) * w (subringIdentity D (s 0 / s 3)))
      (w (s 1 / s 3) * w (subringIdentity D (s 1 / s 3))) := by
  have h0 := aevalElim_16.ne 0
  have h1 := aevalElim_16.ne 1
  have h3 := aevalElim_16.ne 3
  have ha0 : s 0 / s 3 ≠ 0 := div_ne_zero h0 h3
  have hb0Impl : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  refine ⟨?_, ?_⟩
  · have hab : s 0 / s 3 = (s 0 / s 1) * (s 1 / s 3) := by
      field_simp
    rw [hab, subringIdentityIdentity_107 D (div_ne_zero h0 h1) (div_ne_zero h1 h3)]
    exact Valuation.map_add _ _ _
  · have hc : s 2 / s 3 = -1 - s 0 / s 3 - s 1 / s 3 := by
      have := aevalElim_16.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    have hPowIdentity_11 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 h3
    have hwc : w (s 2 / s 3) = 1 := by
      rw [map_div₀, h23, div_self hPowIdentity_11]
    have hDrestrict : D (s 2 / s 3) = -(D (s 0 / s 3) + D (s 1 / s 3)) := by
      rw [hc, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
      ring
    have hom : subringIdentity D (s 2 / s 3) = D (s 2 / s 3) / (s 2 / s 3) := rfl
    rw [hom, map_div₀, hwc, div_one, hDrestrict, Valuation.map_neg,
      ← subringIdentityIdentity_89 D ha0, ← subringIdentityIdentity_89 D hb0Impl]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul]

theorem subringIdentityIdentity_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem powLeMax_31 {x y z : Γ} (h : x ≤ max y z) : x ^ 7 ≤ max (y ^ 7) (z ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_left _ _)
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)

theorem powLeA_3 {a : Γ} (ha : a ≤ 1) : a ^ 7 ≤ a := by
  calc a ^ 7 = a * a ^ 6 := pow_succ' a 6
    _ ≤ a * 1 := mul_le_mul' le_rfl (pow_le_one' ha 6)
    _ = a := mul_one a

theorem lamIdentity_112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2 : w 2 < 1) (h01Impl : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s) :
    smallerPairValuationRatio w s = w (s 1 / s 3) ∧ pp D w s 1 3 = w (s 1 / s 3) * w (lam D s) ^ 7 ∧
    pp D w s 0 1 = w (s 0 / s 3) * w (s 1 / s 3) * w (subringIdentity D (s 0 / s 1)) ^ 7 ∧
    Arithmetic.LevelSeven.maxWronskianRatio D w s ≤ max (w (s 1 / s 3) * w (lam D s) ^ 7) (w (s 0 / s 3) * w (subringIdentity D (s 0 / s 1)) ^ 7) :=
      by
  have hNeInProof := aevalElim_16.ne
  have hle : ∀ i, w (s i) ≤ maxCoordinateValuation w s := fun i =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ i)
  have hN : 0 < maxCoordinateValuation w s := by rw [← h3s]; exact (Valuation.pos_iff w).2 (hNeInProof 3)
  have inlInr : maxCoordinateValuation w s ≠ 0 := ne_of_gt hN
  have hr : ∀ i, w (s i / s 3) = w (s i) / maxCoordinateValuation w s := fun i => by rw [map_div₀, h3s]
  have hom : ∀ i j, subringIdentity D (s i / s j) = subringIdentity D (s i) - subringIdentity D (s j) := fun i j =>
    subringIdentityIdentity_34 D (hNeInProof i) (hNeInProof j)
  have hpp : ∀ i j, pp D w s i j =
      w (s i / s 3) * w (s j / s 3) * w (subringIdentity D (s i) - subringIdentity D (s j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hr, hr, ← hom, map_mul, map_mul, map_pow, div_mul_div_comm, div_mul_eq_mul_div, sq]
  have hr2Impl : w (s 2 / s 3) = 1 := by rw [hr, h2s, div_self inlInr]
  have hr3Impl : w (s 3 / s 3) = 1 := by rw [hr, h3s, div_self inlInr]
  have hμ : w (s 1 / s 3) ≤ 1 := by
    rw [hr, div_le_one₀ hN]
    exact hle 1
  have hLe_149 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [hr, hr, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h01Impl le_rfl
  have hα : w (s 0 / s 3) ≤ 1 := le_trans hLe_149 hμ
  have hscImpl : smallerPairValuationRatio w s = w (s 1 / s 3) := by
    unfold smallerPairValuationRatio
    rw [max_eq_right h01Impl, h2s, h3s, max_self, min_eq_left (hle 1), hr]
  refine ⟨hscImpl, ?_, ?_, ?_⟩
  · rw [hpp, hr3Impl, mul_one, ← hom]; rfl
  · rw [hpp, ← hom]
  · obtain ⟨hP, hC⟩ := subringIdentityLeMax_7 D w s aevalElim_16 (h2s.trans h3s.symm)
    simp only [hom] at hP hC
    set α := w (s 0 / s 3) with hLogIdentity_17
    set μ := w (s 1 / s 3) with fractionalIdeal_5
    set T := w (subringIdentity D (s 0) - subringIdentity D (s 1)) with hTdef
    set L := w (subringIdentity D (s 1) - subringIdentity D (s 3)) with hLdef
    set P := w (subringIdentity D (s 0) - subringIdentity D (s 3)) with hPdef
    set C := w (subringIdentity D (s 2) - subringIdentity D (s 3)) with hCdef
    have hlam : w (lam D s) = L := by unfold lam; rw [hom]
    have hT0Impl : w (subringIdentity D (s 0 / s 1)) = T := by rw [hom]
    rw [hlam, hT0Impl]
    set B := max (μ * L ^ 7) (α * T ^ 7) with hB
    have hαx : ∀ x, x ≤ max T L → α * x ^ 7 ≤ B := by
      intro x hx
      rcases le_max_iff.1 hx with h | h
      · exact le_trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) (le_max_right _ _)
      · exact le_trans (mul_le_mul' hLe_149 (pow_le_pow_left₀ zero_le h 7)) (le_max_left _ _)
    have hC' : C ≤ max (α * T) (μ * L) := by
      refine le_trans hC (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.1 hP with h | h
      · exact le_trans (mul_le_mul' le_rfl h) (le_max_left _ _)
      · exact le_trans (mul_le_mul' hLe_149 h) (le_max_right _ _)
    have hIntermediateFieldIdentity_13 : α * T ≤ T := mul_le_of_le_one_left' hα
    have hPowEqPowLtPowLeft_3 : μ * L ≤ L := mul_le_of_le_one_left' hμ
    have hMaxEqLeTrans_8 : C ≤ max T L := le_trans hC' (max_le_max hIntermediateFieldIdentity_13 hPowEqPowLtPowLeft_3)
    have hAddSubgroupBound : w (subringIdentity D (s 0) - subringIdentity D (s 2)) ≤ max T L := by
      have : subringIdentity D (s 0) - subringIdentity D (s 2) = (subringIdentity D (s 0) - subringIdentity D (s 3)) - (subringIdentity D (s 2) - subringIdentity D (s 3)) := by
        ring
      rw [this]; exact le_trans (w.map_sub _ _) (max_le hP hMaxEqLeTrans_8)
    have h12 : w (subringIdentity D (s 1) - subringIdentity D (s 2)) ≤ max L (α * T) := by
      have : subringIdentity D (s 1) - subringIdentity D (s 2) = (subringIdentity D (s 1) - subringIdentity D (s 3)) - (subringIdentity D (s 2) - subringIdentity D (s 3)) := by
        ring
      rw [this]
      refine le_trans (w.map_sub _ _) (max_le (le_max_left _ _) (le_trans hC' ?_))
      exact max_le (le_max_right _ _) (le_trans hPowEqPowLtPowLeft_3 (le_max_left _ _))
    have matrixInProof_123 : α * μ * T ^ 7 ≤ B := by
      rw [mul_right_comm]
      exact le_trans (mul_le_of_le_one_right' hμ) (le_max_right _ _)
    have hMaxEqMapAdd_2 : α * 1 * P ^ 7 ≤ B := by rw [mul_one]; exact hαx P hP
    have hMaxEqMapAdd : α * 1 * w (subringIdentity D (s 0) - subringIdentity D (s 2)) ^ 7 ≤ B := by rw [mul_one]; exact hαx _ hAddSubgroupBound
    have matrixInProof_154 : μ * 1 * L ^ 7 ≤ B := by rw [mul_one]; exact le_max_left _ _
    have matrixInProof_157 : 1 * 1 * C ^ 7 ≤ B := by
      rw [one_mul, one_mul]
      refine le_trans (powLeMax_31 hC') (max_le ?_ ?_)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (powLeA_3 hα) le_rfl) (le_max_right _ _)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (powLeA_3 hμ) le_rfl) (le_max_left _ _)
    have valueEqZero_94 : μ * 1 * w (subringIdentity D (s 1) - subringIdentity D (s 2)) ^ 7 ≤ B := by
      rw [mul_one]
      refine le_trans (mul_le_mul' le_rfl (powLeMax_31 h12)) ?_
      rcases max_cases (L ^ 7) ((α * T) ^ 7) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_max_left _ _
      · rw [mul_pow]
        refine le_trans (mul_le_of_le_one_left' hμ) ?_
        exact le_trans (mul_le_mul' (powLeA_3 hα) le_rfl) (le_max_right _ _)
    have hsym : ∀ i j, pp D w s j i = pp D w s i j := by
      intro i j; rw [hpp, hpp, mul_comm (w (s j / s 3)), Valuation.map_sub_swap]
    have hdiag : ∀ i, pp D w s i i ≤ B := by
      intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le
    have invPosCastPosLt : pp D w s 0 1 ≤ B := by rw [hpp]; exact matrixInProof_123
    have hNonnegativeEqKey_2 : pp D w s 0 2 ≤ B := by rw [hpp, hr2Impl]; exact hMaxEqMapAdd
    have addIdentity_62 : pp D w s 0 3 ≤ B := by rw [hpp, hr3Impl]; exact hMaxEqMapAdd_2
    have nonnegativeIdentity_3 : pp D w s 1 2 ≤ B := by rw [hpp, hr2Impl]; exact valueEqZero_94
    have hNonnegativeEqKey : pp D w s 1 3 ≤ B := by rw [hpp, hr3Impl]; exact matrixInProof_154
    have hNonnegativeEqLeMaxRight : pp D w s 2 3 ≤ B := by rw [hpp, hr2Impl, hr3Impl]; exact matrixInProof_157
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨i, j⟩ := c
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | exact invPosCastPosLt | exact hNonnegativeEqKey_2 | exact addIdentity_62 | exact nonnegativeIdentity_3 | exact hNonnegativeEqKey | exact hNonnegativeEqLeMaxRight
      | (rw [hsym]; first | exact invPosCastPosLt | exact hNonnegativeEqKey_2 | exact addIdentity_62 | exact nonnegativeIdentity_3 | exact hNonnegativeEqKey | exact hNonnegativeEqLeMaxRight)

theorem arithmeticEqLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2 : w 2 < 1) (h01Impl : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s)
    (hnn : Arithmetic.LevelSeven.pairedWronskianRatio D w s < smallerPairValuationRatio w s ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w s) :
    Arithmetic.LevelSeven.maxWronskianRatio D w s = w (s 1 / s 3) * w (lam D s) ^ 7 ∧ smallerPairValuationRatio w s = w (s 1 / s 3) ∧ w (s 0 / s 3) * w
      (subringIdentity D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  obtain ⟨hscImpl, h13, hMapDivIdentity, hep⟩ :=
    lamIdentity_112 D w s aevalElim_16 h2 h01Impl h2s h3s
  set μ := w (s 1 / s 3) with hμ
  have hμ1 : μ ≤ 1 := by
    rw [hμ, map_div₀, h3s]
    have hpos : 0 < maxCoordinateValuation w s := lt_of_lt_of_le ((Valuation.pos_iff w).2 (aevalElim_16.ne 1))
      (Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1))
    rw [div_le_one₀ hpos]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hLamEqBy_28 : μ * w (lam D s) ^ 7 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w s := by
    rw [← h13]; unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w s c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
  have hArithmeticEqLeMaxLeft : w (s 0 / s 3) * μ * w (subringIdentity D (s 0 / s 1)) ^ 7 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w s := by
    rw [← hMapDivIdentity]; unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact le_max_left _ _
  have hab : w (s 0 / s 3) * w (subringIdentity D (s 0 / s 1)) ^ 7 ≤ μ * w (lam D s) ^ 7 := by
    by_contra hnlt
    have hlt := lt_of_not_ge hnlt
    have hAevalIdentity_76 : Arithmetic.LevelSeven.maxWronskianRatio D w s ≤ w (s 0 / s 3) * w (subringIdentity D (s 0 / s 1)) ^ 7 :=
      le_trans hep (max_le hlt.le le_rfl)
    have hc : smallerPairValuationRatio w s ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w s ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w s := by
      rw [hscImpl]
      calc μ ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w s = μ * (μ * Arithmetic.LevelSeven.maxWronskianRatio D w s) := by rw [pow_two, mul_assoc]
        _ ≤ 1 * (μ * Arithmetic.LevelSeven.maxWronskianRatio D w s) := mul_le_mul_left hμ1 _
        _ = μ * Arithmetic.LevelSeven.maxWronskianRatio D w s := one_mul _
        _ ≤ μ * (w (s 0 / s 3) * w (subringIdentity D (s 0 / s 1)) ^ 7) := mul_le_mul_right               hAevalIdentity_76 _
        _ = w (s 0 / s 3) * μ * w (subringIdentity D (s 0 / s 1)) ^ 7 := by
          rw [← mul_assoc, mul_comm μ]
        _ ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w s := hArithmeticEqLeMaxLeft
    exact absurd hnn (not_lt.2 hc)
  refine ⟨le_antisymm (le_trans hep (max_le le_rfl hab)) hLamEqBy_28, hscImpl, hab⟩

theorem powLeLam_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2 : w 2 < 1)
    (h01Impl : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < maxCoordinateValuation w s)
    (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s)
    (valuationAlgebraMap_5 : ¬ CondSuccCondition D w s) (hz : Arithmetic.LevelSeven.dEqAdd D w δ s = Arithmetic.LevelSeven.maxNonnegative_2 D w δ s)
    (hCardLeR : Arithmetic.LevelSeven.dEqAdd D w δ s = (smallerPairValuationRatio w s * Arithmetic.LevelSeven.maxWronskianRatio D w s) ^ 14) (hscImpl : smallerPairValuationRatio w s = w (s 1 / s 3))
    (hep : Arithmetic.LevelSeven.maxWronskianRatio D w s = w (s 1 / s 3) * w (lam D s) ^ 7) (hL : w (lam D s) ≠ 0) :
    w (s 0 / s 3) * w (jjImpl D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  have hNeInProof := aevalElim_16.ne
  have hn0Impl : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNeInProof i)
  have hA : maxCoordinateValuation w s ≠ 0 := by rw [← h3s]; exact hn0Impl 3
  have hToRealEqENNReal : 0 < maxCoordinateValuation w s := zero_lt_iff.2 hA
  have hμ : w (s 1 / s 3) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hn0Impl 1) (hn0Impl 3)
  have hClosedBallMembership : smallerPairValuationRatio w s * Arithmetic.LevelSeven.maxWronskianRatio D w s ≠ 0 := by
    rw [hscImpl, hep]; exact mul_ne_zero hμ (mul_ne_zero hμ (pow_ne_zero _ hL))
  have hz' : (smallerPairValuationRatio w s * Arithmetic.LevelSeven.maxWronskianRatio D w s) ^ 6 * Arithmetic.LevelSeven.maxNonnegative D w δ s ^ 8 ≤
      (smallerPairValuationRatio w s * Arithmetic.LevelSeven.maxWronskianRatio D w s) ^ 6 * (smallerPairValuationRatio w s * Arithmetic.LevelSeven.maxWronskianRatio D w s) ^ 8 := by
    rw [← pow_add, ← hCardLeR, hz]
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hMulLeMulIffRightIdentity := (mul_le_mul_iff_right₀ (zero_lt_iff.2 (pow_ne_zero 6 hClosedBallMembership))).1 hz'
  have hjs : Arithmetic.LevelSeven.maxNonnegative D w δ s ≤ smallerPairValuationRatio w s * Arithmetic.LevelSeven.maxWronskianRatio D w s :=
    (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 hMulLeMulIffRightIdentity
  have h0 : w (s 0) ≠ maxCoordinateValuation w s :=
    ne_of_lt (lt_of_le_of_lt h01Impl h1)
  have e0 : existsFrameFlat s 0 = s 2 := rfl
  have e1 : existsFrameFlat s 1 = s 3 := rfl
  have e2 : existsFrameFlat s 2 = s 0 := rfl
  have e3Impl : existsFrameFlat s 3 = s 1 := rfl
  have hle : ∀ j, w (s j) ≤ maxCoordinateValuation w s := fun j =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ j)
  have hnA : maxCoordinateValuation w (existsFrameFlat s) = maxCoordinateValuation w s := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (congrArg w e0).le.trans (hle 2)
      · exact (congrArg w e1).le.trans (hle 3)
      · exact (congrArg w e2).le.trans (hle 0)
      · exact (congrArg w e3Impl).le.trans (hle 1)
    · rw [← h3s, ← e1]
      exact Finset.le_sup (f := fun i => w (existsFrameFlat s i)) (Finset.mem_univ 1)
  unfold Arithmetic.LevelSeven.maxNonnegative at hjs
  rw [if_neg valuationAlgebraMap_5, if_neg h0] at hjs
  unfold matrixIdentityEqToP at hjs
  rw [hnA, hscImpl, hep, Fin.prod_univ_four, e0, e1, e2, e3Impl] at hjs
  have h4 : maxCoordinateValuation w s ^ 4 = w (s 2 * s 3 ^ 3) := by
    rw [map_mul, map_pow, h2s, h3s, ← pow_succ']
  rw [h4, ← map_div₀] at hjs
  have hF : s 2 * s 3 * s 0 * s 1 * jjImpl D δ (s 3 / s 1) (s 0 / s 1) ^ 7 / (s 2 * s 3 ^ 3) =
      s 0 / s 3 * jjImpl D δ (s 3 / s 1) (s 0 / s 1) ^ 7 * (s 1 / s 3) := by
    have := hNeInProof 2
    have := hNeInProof 3
    field_simp
  rw [hF, map_mul, ← mul_assoc, mul_right_comm (w (s 1 / s 3)) (w (s 1 / s 3))] at hjs
  have hfin := (mul_le_mul_iff_left₀ (zero_lt_iff.2 hμ)).1 hjs
  rw [map_mul, map_pow] at hfin
  exact hfin

theorem maxLeMul_8 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) :
    (∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b)) ∧
    ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hap.add a b
    simpa only [Nat.cast_ofNat] using this
  · have := hap.mul a b
    simpa only [Nat.cast_ofNat] using this

theorem addNegCancelMapNegLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  obtain ⟨haddImpl, hmul⟩ := maxLeMul_8 hap
  have h0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simpa using this
  have hm : w (δ (-1)) ≤ w 2 := by
    have := haddImpl 1 (-1)
    rw [add_neg_cancel, h0, w.map_neg 1, max_self, w.map_one, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1
  exact ⟨h0, h1, hm⟩

theorem addIdentity_758 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (-g) / (-g) = δ g / g + e := by
  obtain ⟨-, -, hm⟩ := addNegCancelMapNegLe hap
  have hY := (maxLeMul_8 hap).2 (-1) g
  rw [w.map_neg 1, w.map_one, one_mul, neg_one_mul] at hY
  refine ⟨-(δ (-g) + δ g) / g, ?_, by field_simp; ring⟩
  have key : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]
    refine Valuation.map_add_le _ hY ?_
    rw [map_mul, mul_comm (w 2)]
    exact mul_le_mul' le_rfl hm
  rw [map_div₀, Valuation.map_neg]
  exact div_le_of_le_mul₀ zero_le' zero_le' key

theorem addIdentity_1001 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (1 / g) / (1 / g) = -(δ g / g) + e := by
  obtain ⟨-, h1, -⟩ := addNegCancelMapNegLe hap
  have hY := (maxLeMul_8 hap).2 g (1 / g)
  have hg1 : g * (1 / g) = 1 := mul_one_div_cancel hg
  have hw1 : w g * w (1 / g) = 1 := by rw [← map_mul, hg1, map_one]
  rw [hw1, mul_one, hg1] at hY
  refine ⟨δ (1 / g) / (1 / g) + δ g / g, ?_, by ring⟩
  have e : δ (1 / g) / (1 / g) + δ g / g = δ 1 - (δ 1 - g * δ (1 / g) - 1 / g * δ g) := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e]
  exact Valuation.map_sub_le _ h1 hY

theorem mulEqAdd_71 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (a * b) / (a * b) = δ a / a + δ b / b + e := by
  have hY := (maxLeMul_8 hap).2 a b
  refine ⟨(δ (a * b) - a * δ b - b * δ a) / (a * b), ?_, by field_simp; ring⟩
  rw [map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le' zero_le' hY

theorem subringIdentityIdentity_108 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    subringIdentity D (a * b) = subringIdentity D a + subringIdentity D b := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_142 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) :
    subringIdentity D (-g) = subringIdentity D g ∧ subringIdentity D (1 / g) = -subringIdentity D g := by
  refine ⟨by unfold subringIdentity; rw [D.map_neg, neg_div_neg_eq], ?_⟩
  have h := subringIdentityIdentity_108 D hg (one_div_ne_zero hg)
  rw [mul_one_div_cancel hg] at h
  have h1 : subringIdentity D 1 = 0 := by unfold subringIdentity; rw [D.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination -h

theorem symbolEqSubringIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a b : F) :
    symbol D δ a b = δ a / a * subringIdentity D b - δ b / b * subringIdentity D a := by
  unfold symbol subringIdentity
  ring


theorem addLeMax_21 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ (-g) (-h) + jjImpl D δ (1 / g) (h / g)) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) ∧
    w (jjImpl D δ (-g) h - jjImpl D δ g h) ≤ w (subringIdentity D h) := by
  have hdivImpl : ∀ (x : F) (M : Γ), w x ≤ w 2 * M → w (x / 2) ≤ M := by
    intro x M hx
    rw [map_div₀]
    exact div_le_of_le_mul₀ zero_le' zero_le' (by rwa [mul_comm] at hx)
  have htermImpl : ∀ (e x : F) (M : Γ), w e ≤ w 2 → w x ≤ M → w (e * x) ≤ w 2 * M := by
    intro e x M he hx
    rw [map_mul]
    exact mul_le_mul' he hx
  obtain ⟨e1, he1, hl1Impl⟩ := addIdentity_758 hap hg
  obtain ⟨e2, he2Impl, hl2Impl⟩ := addIdentity_758 hap hh
  obtain ⟨e3Impl, hExpIdentity_2, realInProof_36⟩ := addIdentity_1001 hap hg
  obtain ⟨e5, hExpIdentity_6, hLBound⟩ := mulEqAdd_71 hap hh (one_div_ne_zero hg)
  obtain ⟨hPrimrecSuccIdentity, hPowIdentity_59⟩ := subringIdentityIdentity_142 D hg
  obtain ⟨hPrimrecSuccIdentity_2, -⟩ := subringIdentityIdentity_142 D hh
  have hOneDivNeZeroIdentity := subringIdentityIdentity_108 D hh (one_div_ne_zero hg)
  have hGLeM : w (subringIdentity D g) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := le_max_left _ _
  have hHDvdM : w (subringIdentity D h) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := le_max_right _ _
  constructor
  · unfold jjImpl
    rw [← add_div]
    apply hdivImpl
    have key : symbol D δ (-g) (-h) + symbol D δ (1 / g) (h / g) =
        e1 * subringIdentity D h - e2 * subringIdentity D g + e3Impl * subringIdentity D h + e5 * subringIdentity D g := by
      rw [div_eq_mul_one_div h g, symbolEqSubringIdentity_6, symbolEqSubringIdentity_6,
        hl1Impl, hl2Impl, hLBound, realInProof_36, hOneDivNeZeroIdentity, hPowIdentity_59, hPrimrecSuccIdentity, hPrimrecSuccIdentity_2]
      ring
    rw [key]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · exact htermImpl _ _ _ he1 hHDvdM
    · exact htermImpl _ _ _ he2Impl hGLeM
    · exact htermImpl _ _ _ hExpIdentity_2 hHDvdM
    · exact htermImpl _ _ _ hExpIdentity_6 hGLeM
  · unfold jjImpl
    rw [← sub_div]
    apply hdivImpl
    have key : symbol D δ (-g) h - symbol D δ g h = e1 * subringIdentity D h := by
      rw [symbolEqSubringIdentity_6, symbolEqSubringIdentity_6, hl1Impl, hPrimrecSuccIdentity]
      ring
    rw [key]
    exact htermImpl _ _ _ he1 le_rfl

theorem aLtB_10 {a b : Γ} (h : a ^ 7 < b ^ 7) : a < b := by
  by_contra hc
  exact absurd h (not_lt.2 (pow_le_pow_left₀ zero_le (not_lt.1 hc) 7))

theorem powLtMul_3 {α μ L T J x : Γ} (hLe_149 : α ≤ μ) (hμ : μ < 1) (hL : L ≠ 0)
    (hT : μ * L < T) (hB : α * T ^ 7 ≤ μ * L ^ 7) (hJImpl : α * J ^ 7 ≤ μ * L ^ 7)
    (hx : x ≤ J ∨ x ≤ T ∨ x ≤ L) : α * x ^ 2 < L * T := by
  have hL0Impl : 0 < L := zero_lt_iff.2 hL
  have hα1 : α < 1 := lt_of_le_of_lt hLe_149 hμ
  have eNNRealOfReal_10 : α * L < T := lt_of_le_of_lt (mul_le_mul_left hLe_149 L) hT
  have hT0Impl : 0 < T := lt_of_le_of_lt zero_le hT
  have hAlgebraMapLeT : α * L ^ 2 < L * T := by
    calc α * L ^ 2 = (α * L) * L := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T * L := mul_lt_mul_of_pos_right eNNRealOfReal_10 hL0Impl
      _ = L * T := mul_comm _ _
  have hcTImpl : α * T ^ 2 < L * T := by
    have hIntermediateFieldIdentity_13 : α * T < L := by
      apply aLtB_10
      have h6Impl : α ^ 6 * μ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le hα1.le)) hμ
      calc (α * T) ^ 7 = α ^ 6 * (α * T ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ α ^ 6 * (μ * L ^ 7) := mul_le_mul_right hB _
        _ = (α ^ 6 * μ) * L ^ 7 := (mul_assoc _ _ _).symm
        _ < L ^ 7 := mul_lt_of_lt_one_left (pow_pos hL0Impl 7) h6Impl
    calc α * T ^ 2 = (α * T) * T := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < L * T := mul_lt_mul_of_pos_right hIntermediateFieldIdentity_13 hT0Impl
  have hcJ : α * J ^ 2 < L * T := by
    apply aLtB_10
    have hPowEqPowLtPowLeft_3 : (μ * L) ^ 7 < T ^ 7 := pow_lt_pow_left₀ hT zero_le (by norm_num)
    have h5 : α ^ 5 * μ ^ 2 ≤ μ ^ 7 := by
      calc α ^ 5 * μ ^ 2 ≤ μ ^ 5 * μ ^ 2 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le hLe_149 5) _
        _ = μ ^ 7 := (pow_add _ _ _).symm
    calc (α * J ^ 2) ^ 7 = α ^ 5 * (α * J ^ 7) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ α ^ 5 * (μ * L ^ 7) ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le hJImpl 2) _
      _ = (α ^ 5 * μ ^ 2) * L ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ μ ^ 7 * L ^ 14 := mul_le_mul_left h5 _
      _ = (μ * L) ^ 7 * L ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T ^ 7 * L ^ 7 := mul_lt_mul_of_pos_right hPowEqPowLtPowLeft_3 (pow_pos hL0Impl 7)
      _ = (L * T) ^ 7 := by rw [mul_pow, mul_comm]
  have mono : ∀ y, x ≤ y → α * y ^ 2 < L * T → α * x ^ 2 < L * T := fun y hy h =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hy 2) _) h
  rcases hx with h | h | h
  · exact mono _ h hcJ
  · exact mono _ h hcTImpl
  · exact mono _ h hAlgebraMapLeT


theorem swapLtLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q)
    (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2 : w 2 < 1) (h01Impl : w (s 0) ≤ w (s 1))
      (h1 : w (s 1) < maxCoordinateValuation w s)
    (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (subringIdentity D (s 0 / s 1)))
    (hB : w (s 0 / s 3) * w (subringIdentity D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
    (hJImpl : w (s 0 / s 3) * w (jjImpl D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
      :
    w (s 0 / s 3 * prodMemF D δ q (s ∘ swap 0 2)) < w (lam D s) * w (subringIdentity D (s 0 / s 1)) := by
  have hNeInProof := aevalElim_16.ne
  set a := s 0 / s 3 with mvPowerSeriesSlice
  set b := s 1 / s 3 with hcposInProof_3
  have ha0 : a ≠ 0 := div_ne_zero (hNeInProof 0) (hNeInProof 3)
  have hb0Impl : b ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hlam : lam D s = subringIdentity D b := rfl
  have hom : ∀ x : F, subringIdentity D (-x) = subringIdentity D x := fun x => by
    unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
  have hform : prodMemF D δ q (s ∘ swap 0 2) = natDegreeIdentity D δ q (-b) (-a) := by
    unfold prodMemF
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div, mvPowerSeriesSlice, hcposInProof_3]
  have h3 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (hNeInProof 3)
  have hLe_149 : w a ≤ w b := by
    rw [mvPowerSeriesSlice, hcposInProof_3, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left h01Impl _
  have hμ : w b < 1 := by
    rw [hcposInProof_3, map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h1)).2 h1
  have hα0 : w a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have hLtOfLtOfLeIdentity : 0 < w (subringIdentity D (s 0 / s 1)) := lt_of_le_of_lt zero_le hT
  have hL : w (lam D s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hB
    have := le_antisymm hB zero_le
    rcases mul_eq_zero.1 this with h | h
    · exact hα0 h
    · exact hLtOfLtOfLeIdentity.ne' (pow_eq_zero_iff (by norm_num) |>.1 h)
  rw [hlam] at hL hT hB hJImpl ⊢
  have hsq := fun x => @powLtMul_3 (w a) (w b) (w (subringIdentity D b)) (w (subringIdentity D (s 0 / s 1)))
    (w (jjImpl D δ (s 3 / s 1) (s 0 / s 1))) x hLe_149 hμ hL hT hB hJImpl
  have hPrimrecSuccEqZero_4 : w (subringIdentity D a) ≤ w (subringIdentity D (s 0 / s 1)) ∨ w (subringIdentity D a) ≤ w (subringIdentity D b) :=
    le_max_iff.1 (subringIdentityLeMax_7 D w s aevalElim_16 (h2s.trans h3s.symm)).1
  have hJ' : w (jjImpl D δ (-b) (-a)) ≤ w (jjImpl D δ (s 3 / s 1) (s 0 / s 1)) ∨
      w (jjImpl D δ (-b) (-a)) ≤ w (subringIdentity D (s 0 / s 1)) ∨ w (jjImpl D δ (-b) (-a)) ≤ w (subringIdentity D b) := by
    obtain ⟨hF, -⟩ := addLeMax_21 D w δ hap b a hb0Impl ha0
    have e1 : 1 / b = s 3 / s 1 := by rw [hcposInProof_3, one_div_div]
    have e2 : a / b = s 0 / s 1 := by
      rw [mvPowerSeriesSlice, hcposInProof_3]; field_simp [hNeInProof 1, hNeInProof 3]
    rw [e1, e2] at hF
    have hs : jjImpl D δ (-b) (-a) = (jjImpl D δ (-b) (-a) + jjImpl D δ (s 3 / s 1) (s 0 / s 1)) -
        jjImpl D δ (s 3 / s 1) (s 0 / s 1) := by ring
    have hle : w (jjImpl D δ (-b) (-a)) ≤ max (w (jjImpl D δ (-b) (-a) + jjImpl D δ (s 3 / s 1) (s 0 / s 1)))
        (w (jjImpl D δ (s 3 / s 1) (s 0 / s 1))) :=
      calc w (jjImpl D δ (-b) (-a)) = w ((jjImpl D δ (-b) (-a) + jjImpl D δ (s 3 / s 1) (s 0 / s 1)) -
            jjImpl D δ (s 3 / s 1) (s 0 / s 1)) := congrArg w hs
        _ ≤ _ := w.map_sub _ _
    rcases le_max_iff.1 hle with h | h
    · rcases le_max_iff.1 (h.trans hF) with h' | h'
      · right; right; exact h'
      · rcases hPrimrecSuccEqZero_4 with h'' | h''
        · right; left; exact h'.trans h''
        · right; right; exact h'.trans h''
    · left; exact h
  have hq : ∀ g : F, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le
  rw [hform]
  unfold natDegreeIdentity
  rw [hom, hom, mul_add, mul_add, mul_add]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow]; exact hsq _ hJ'
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (hPrimrecSuccEqZero_4.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (Or.inr (Or.inr le_rfl))
  · rw [map_mul, map_mul]
    rcases hPrimrecSuccEqZero_4 with h | h
    · calc w a * (w (subringIdentity D b) * w (subringIdentity D a)) ≤ w a * (w (subringIdentity D b) * w (subringIdentity D (s 0 / s 1))) :=
            mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (subringIdentity D b) * w (subringIdentity D (s 0 / s 1)) :=
            mul_lt_of_lt_one_left (mul_pos (zero_lt_iff.2 hL) hLtOfLtOfLeIdentity) (lt_of_le_of_lt hLe_149 hμ)
    · calc w a * (w (subringIdentity D b) * w (subringIdentity D a)) ≤ w a * w (subringIdentity D b) ^ 2 := by
            rw [sq]; exact mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (subringIdentity D b) * w (subringIdentity D (s 0 / s 1)) := hsq _ (Or.inr (Or.inr le_rfl))

theorem swapEqLam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s)
    (h2 : w 2 < 1) (h01Impl : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < maxCoordinateValuation w s)
    (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (subringIdentity D (s 0 / s 1)))
    (finsuppSingle_53 : w (s 0 / s 3 * prodMemF D δ q (s ∘ swap 0 2)) < w (lam D s) * w (subringIdentity D (s 0 / s 1))) :
    w (s 0 * prodMemF D δ q (s ∘ swap 0 2) / s 2 ^ 2 + subringIdentity D (s 1 / s 3) * gam D s / s 2) =
      w (lam D s * subringIdentity D (s 0 / s 1) / s 2) := by
  have hNeInProof := aevalElim_16.ne
  have hN : maxCoordinateValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hNeInProof 3)
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hμ : w (s 1 / s 3) < 1 := by
    rw [map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le' h1)).2 h1
  have hLe_149 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right h01Impl zero_le'
  have hα : w (s 0 / s 3) < 1 := lt_of_le_of_lt hLe_149 hμ
  have hPowEqPolynomial : 0 < w (subringIdentity D (s 0 / s 1)) := lt_of_le_of_lt zero_le' hT
  obtain ⟨hB1, hB2⟩ := subringIdentityLeMax_7 D w s aevalElim_16 (h2s.trans h3s.symm)
  have hIntermediateFieldIdentity_13 : w (s 0 / s 3) * w (subringIdentity D (s 0 / s 3)) < w (subringIdentity D (s 0 / s 1)) := by
    rcases max_choice (w (subringIdentity D (s 0 / s 1))) (w (subringIdentity D (s 1 / s 3))) with hm | hm
    · rw [hm] at hB1
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hB1) (mul_lt_of_lt_one_left hPowEqPolynomial hα)
    · rw [hm] at hB1
      calc w (s 0 / s 3) * w (subringIdentity D (s 0 / s 3)) ≤ w (s 1 / s 3) * w (subringIdentity D (s 1 / s 3)) :=
            mul_le_mul' hLe_149 hB1
        _ < _ := hT
  have h23 : w (subringIdentity D (s 2 / s 3)) < w (subringIdentity D (s 0 / s 1)) :=
    lt_of_le_of_lt hB2 (max_lt hIntermediateFieldIdentity_13 hT)
  have hgam : w (gam D s) = w (subringIdentity D (s 0 / s 1)) := by
    unfold gam; exact Valuation.map_add_eq_of_lt_left _ h23
  have hB : w (subringIdentity D (s 1 / s 3) * gam D s / s 2) = w (lam D s * subringIdentity D (s 0 / s 1) / s 2) := by
    simp only [map_mul, map_div₀, hgam]; rfl
  have hA : w (s 0 * prodMemF D δ q (s ∘ swap 0 2) / s 2 ^ 2) <
      w (lam D s * subringIdentity D (s 0 / s 1) / s 2) := by
    have he1 : s 0 * prodMemF D δ q (s ∘ swap 0 2) / s 2 ^ 2 =
        s 0 / s 3 * prodMemF D δ q (s ∘ swap 0 2) * (s 3 / s 2) / s 2 := by
      field_simp [hNeInProof 2, hNeInProof 3]
    have hs2Impl : 0 < w (s 2) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hNeInProof 2))
    have hl : w (s 0 * prodMemF D δ q (s ∘ swap 0 2) / s 2 ^ 2) =
        w (s 0 / s 3 * prodMemF D δ q (s ∘ swap 0 2)) / w (s 2) := by
      rw [he1, map_div₀, map_mul, h32, mul_one]
    have hr : w (lam D s * subringIdentity D (s 0 / s 1) / s 2) =
        w (lam D s) * w (subringIdentity D (s 0 / s 1)) / w (s 2) := by
      rw [map_div₀, map_mul]
    rw [hl, hr, div_lt_div_iff_of_pos_right hs2Impl]
    exact finsuppSingle_53
  rw [Valuation.map_add_eq_of_lt_right _ (hB ▸ hA), hB]

theorem finCasesEquiv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (s : Fin 4 → F)
    (h0 : w (s 0) < w (s 2)) (h0Impl : w (s 0) < w (s 3)) (hnc : ¬ w (s 0 + s 1) < w (s 1)) :
    ∀ i, ¬ CondSuccCondition D w (toFunInvFun i s) := by
  intro i hN
  obtain ⟨-, h, -⟩ := hN
  fin_cases i
  · exact hnc (by simpa [toFunInvFun] using h)
  · have h' : w (s 0 + s 2) < w (s 2) := by simpa [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h0] at h'; exact lt_irrefl _ h'
  · have h' : w (s 0 + s 3) < w (s 3) := by simpa [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h0Impl] at h'; exact lt_irrefl _ h'

theorem powBoundInProof_1771 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2 : w 2 < 1)
    (h01Impl : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < maxCoordinateValuation w s)
    (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s)
    (hnc : ¬ w (s 0 + s 1) < w (s 1)) (hT : w (s 1 / s 3) * w (lam D s) < w (subringIdentity D (s 0 / s 1)))
    (finsuppSingle_53 : w (s 0 / s 3 * prodMemF D δ q (s ∘ swap 0 2)) < w (lam D s) * w (subringIdentity D (s 0 / s 1)))
    (hq : ∀ E, GamEquivCondition D w δ q s E → isUnitIffEval w s E ≤ w 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D w δ s)
    (hCardLeR : Arithmetic.LevelSeven.dEqAdd D w δ s = (smallerPairValuationRatio w s * Arithmetic.LevelSeven.maxWronskianRatio D w s) ^ 14) (hscImpl : smallerPairValuationRatio w s = w (s 1 / s 3))
    (hep : Arithmetic.LevelSeven.maxWronskianRatio D w s = w (s 1 / s 3) * w (lam D s) ^ 7) :
    w (s 0 / s 1 * tA D s ^ 7) ≤ w 2 ^ 7 * w (s 1 / s 3) ^ 4 / w (s 1 / s 3) ^ 3 := by
  have hNeInProof := aevalElim_16.ne
  by_cases hL : lam D s = 0
  · have : tA D s = 0 := by unfold tA; rw [hL, div_zero]
    rw [this]; simp
  have hN : maxCoordinateValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hNeInProof 3)
  have hNLeP : 0 < maxCoordinateValuation w s := zero_lt_iff.2 hN
  have hlt : w (s 0) < maxCoordinateValuation w s :=
    lt_of_le_of_lt h01Impl h1
  have hE : GamEquivCondition D w δ q s (s 0 * prodMemF D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      subringIdentity D (s 1 / s 3) * gam D s / s 2) :=
    Or.inr ⟨finCasesEquiv D w s (h2s ▸ hlt) (h3s ▸ hlt) hnc,
      Or.inr ⟨hlt, h2s, h3s, rfl⟩⟩
  have hwE := swapEqLam D w δ q s aevalElim_16 h2 h01Impl h1 h2s h3s hT finsuppSingle_53
  have hnuImpl := hq _ hE
  rw [hCardLeR, hscImpl, hep] at hnuImpl
  unfold isUnitIffEval at hnuImpl
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hP : w ((∏ i, s i) ^ 2 * (s 0 * prodMemF D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      subringIdentity D (s 1 / s 3) * gam D s / s 2) ^ 7 / s 0) =
      w (s 0 / s 1 * tA D s ^ 7) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    have e1 : w ((∏ i, s i) ^ 2 * (s 0 * prodMemF D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
        subringIdentity D (s 1 / s 3) * gam D s / s 2) ^ 7 / s 0) =
        w ((∏ i, s i) ^ 2 * (lam D s * subringIdentity D (s 0 / s 1) / s 2) ^ 7 / s 0) := by
      simp only [map_mul, map_div₀, map_pow, hwE]
    have e2 : (∏ i, s i) ^ 2 * (lam D s * subringIdentity D (s 0 / s 1) / s 2) ^ 7 / s 0 =
        s 0 / s 1 * tA D s ^ 7 * ((s 1 / s 3) ^ 3 * lam D s ^ 14) * (s 3 / s 2) ^ 5 := by
      unfold tA
      rw [Fin.prod_univ_four]
      field_simp [hNeInProof 0, hNeInProof 1, hNeInProof 2, hNeInProof 3, hL]
    rw [e1, e2, map_mul, map_pow, h32, one_pow, mul_one, map_mul]
  have hR : w 2 ^ 49 * (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 14 =
      (w (2 ^ 7 * (s 1 / s 3) ^ 4 / (s 1 / s 3) ^ 3) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14)) ^ 7 := by
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp [hNeInProof 1, hNeInProof 3]
  rw [hP, hR] at hnuImpl
  have hc : 0 < w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    refine zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ?_)
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (hNeInProof 1) (hNeInProof 3))) (pow_ne_zero _ hL)
  have h7 := le_of_pow_le_pow_left₀ (by norm_num) zero_le' hnuImpl
  have h8Impl := le_of_mul_le_mul_right h7 hc
  simpa only [map_mul, map_div₀, map_pow] using h8Impl

theorem lamLeMax_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q)
    (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2 : w 2 < 1) (h01Impl : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (s 1 / s 3) * w (lam D s) * w (subringIdentity D (s 0 / s 1)) ≤ max (w (gam_3 D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (jjImpl D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (subringIdentity D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (subringIdentity D ((s 0 + s 1) / s 3))))) := by
  have hs0 := aevalElim_16.ne 0
  have hs1 := aevalElim_16.ne 1
  have hEquivIdentity := aevalElim_16.ne 3
  have hAddNeOff_2 : s 0 + s 1 ≠ 0 := aevalElim_16.off 0 1 (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := aevalElim_16.eq; rw [Fin.sum_univ_four] at this; exact this
  have hc0 : s 1 / s 3 ≠ 0 := div_ne_zero hs1 hEquivIdentity
  have hb0Impl : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero hAddNeOff_2 hEquivIdentity
  have hx1 : s 0 / s 1 + 1 ≠ 0 := by
    rw [div_add_one hs1]; exact div_ne_zero hAddNeOff_2 hs1
  have hbcxImpl : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp
  have hU : -s 1 / s 3 = -(s 1 / s 3) := neg_div _ _
  have hSubringIdentityEqLam : subringIdentity D (-s 1 / s 3) = lam D s := by
    unfold lam subringIdentity; rw [hU, map_neg, neg_div_neg_eq]
  have hDb : D ((s 0 + s 1) / s 3) =
      s 1 / s 3 * D (s 0 / s 1) + (s 0 / s 1 + 1) * D (s 1 / s 3) := by
    rw [hbcxImpl, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
      add_zero]
  have hY : (s 0 + s 1) / s 3 * subringIdentity D (-s 1 / s 3) *
      (subringIdentity D ((s 0 + s 1) / s 3) - subringIdentity D (-s 1 / s 3)) = lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    have key : ∀ c x e f : F, c ≠ 0 → x + 1 ≠ 0 →
        c * (x + 1) * (e / c) * ((c * f + (x + 1) * e) / (c * (x + 1)) - e / c) =
          e / c * c * f := by
      intro c x e f hc hx; field_simp; ring
    rw [hSubringIdentityEqLam]; unfold lam subringIdentity; rw [hDb, hbcxImpl]
    exact key _ _ _ _ hc0 hx1
  have hAddIdentity_171 : 1 + (s 0 + s 1) / s 3 = -(s 2 / s 3) := by
    field_simp
    linear_combination hsum
  have hnA : maxCoordinateValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 hEquivIdentity
  have hAddEqValuation_6 : w (1 + (s 0 + s 1) / s 3) = 1 := by
    rw [hAddIdentity_171, Valuation.map_neg, map_div₀, h2s, h3s, div_self hnA]
  have h1b : 1 + (s 0 + s 1) / s 3 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hAddEqValuation_6; exact zero_ne_one hAddEqValuation_6
  have hH : gam_3 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * natDegreeIdentity D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
        lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    rw [← hY]; unfold gam_3; dsimp only; exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)
  have hw01 : w (s 0) = w (s 1) := by
    by_contra hNeInProof
    exact absurd (w.map_add_eq_of_lt_right (lt_of_le_of_ne h01Impl hNeInProof)) (ne_of_lt hcan)
  have hwx : w (s 0 / s 1) = 1 := by
    rw [map_div₀, hw01, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have hDx : D (s 0 / s 1) = s 0 / s 1 * subringIdentity D (s 0 / s 1) := by
    unfold subringIdentity; rw [mul_div_cancel₀ _ (div_ne_zero hs0 hs1)]
  have hLamIdentity_11 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) =
      w (s 1 / s 3) * w (lam D s) * w (subringIdentity D (s 0 / s 1)) := by
    rw [hDx, map_mul, map_mul, map_mul, hwx, one_mul, mul_comm (w (lam D s))]
  have hkeyImpl : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) ≤ max (w (gam_3 D δ q s))
      (w (((s 0 + s 1) / s 3) ^ 2 * natDegreeIdentity D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3))) := by
    have e : lam D s * (s 1 / s 3) * D (s 0 / s 1) = gam_3 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 -
        ((s 0 + s 1) / s 3) ^ 2 * natDegreeIdentity D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) := by
      rw [hH]; ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) le_rfl)
    rw [map_mul, map_pow, hAddEqValuation_6, one_pow, mul_one]
  have hq1Impl : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg; rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le'
  have hj : w (jjImpl D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3)) ≤
      max (w (jjImpl D δ (s 1 / s 3) ((s 0 + s 1) / s 3))) (w (subringIdentity D ((s 0 + s 1) / s 3))) := by
    have h := (addLeMax_21 D w δ hap (s 1 / s 3) ((s 0 + s 1) / s 3) hc0 hb0Impl).2
    rw [← sub_add_cancel (jjImpl D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3))
      (jjImpl D δ (s 1 / s 3) ((s 0 + s 1) / s 3))]
    exact (Valuation.map_add w _ _).trans
      (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  have hform : w (natDegreeIdentity D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3)) ≤
      max (max (w (jjImpl D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2)
        (w (subringIdentity D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (subringIdentity D ((s 0 + s 1) / s 3)))) := by
    unfold natDegreeIdentity
    rw [hSubringIdentityEqLam, hU]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      refine le_max_of_le_left ?_
      rcases le_total (w (jjImpl D δ (s 1 / s 3) ((s 0 + s 1) / s 3)))
        (w (subringIdentity D ((s 0 + s 1) / s 3))) with h | h
      · rw [max_eq_right h] at hj
        exact le_max_of_le_right (pow_le_pow_left₀ zero_le' hj 2)
      · rw [max_eq_left h] at hj
        exact le_max_of_le_left (pow_le_pow_left₀ zero_le' hj 2)
    · rw [map_mul, map_pow]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      calc _ ≤ 1 * w (subringIdentity D ((s 0 + s 1) / s 3)) ^ 2 :=
            mul_le_mul' (hq1Impl _ (neg_ne_zero.2 hc0)) le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      calc _ ≤ 1 * w (lam D s) ^ 2 := mul_le_mul' (hq1Impl _ hb0Impl) le_rfl
        _ = _ := one_mul _
    · rw [map_mul]
      exact le_max_of_le_right (le_max_right _ _)
  rw [← hLamIdentity_11]
  refine hkeyImpl.trans (max_le_max le_rfl ?_)
  rw [map_mul, map_pow]
  exact mul_le_mul' le_rfl hform

theorem addLeMax_49 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2 : w 2 < 1) (h01Impl : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (subringIdentity D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
  have hNeInProof := aevalElim_16.ne
  have hx : s 1 / s 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hr : s 0 / s 1 ≠ 0 := div_ne_zero (hNeInProof 0) (hNeInProof 1)
  have hb : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp [hNeInProof 1, hNeInProof 3]
  have hDx : D (s 1 / s 3) = s 1 / s 3 * lam D s := by
    unfold lam subringIdentity; rw [mul_div_assoc', eq_div_iff hx, mul_comm]
  have hDr : D (s 0 / s 1) = s 0 / s 1 * subringIdentity D (s 0 / s 1) := by
    unfold subringIdentity; rw [mul_div_assoc', eq_div_iff hr, mul_comm]
  have hDb : D ((s 0 + s 1) / s 3) =
      (s 0 + s 1) / s 3 * lam D s + s 1 / s 3 * (s 0 / s 1 * subringIdentity D (s 0 / s 1)) := by
    rw [hb, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul, hDx, ← hDr]
    ring
  have hr1 : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ h01Impl zero_le
  rw [hDb]
  refine le_trans (w.map_add _ _) (max_le ?_ ?_)
  · exact le_max_of_le_right (by rw [map_mul])
  · apply le_max_of_le_left
    rw [map_mul, map_mul]
    calc w (s 1 / s 3) * (w (s 0 / s 1) * w (subringIdentity D (s 0 / s 1)))
        ≤ w (s 1 / s 3) * (1 * w (subringIdentity D (s 0 / s 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' hr1 le_rfl)
      _ = w (s 1 / s 3) * w (subringIdentity D (s 0 / s 1)) := by rw [one_mul]

theorem gamLeLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2 : w 2 < 1)
    (h01Impl : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : Arithmetic.LevelSeven.pairedWronskianRatio D w s < Arithmetic.LevelSeven.maxWronskianRatio D w s)
    (hCardLeR : Arithmetic.LevelSeven.dEqAdd D w δ s = (smallerPairValuationRatio w s * Arithmetic.LevelSeven.maxWronskianRatio D w s) ^ 6 * Arithmetic.LevelSeven.maxNonnegative D w δ s ^ 8)
    (hlast : ((w (s 0 + s 1) / maxCoordinateValuation w s) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w s ^ 2 / smallerPairValuationRatio w s ^ 5) ^ 7 < Arithmetic.LevelSeven.dEqAdd D w δ s)
    (hq : ∀ E, GamEquivCondition D w δ q s E → isUnitIffEval w s E ≤ w 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D w δ s)
    (hscImpl : smallerPairValuationRatio w s = w (s 1 / s 3)) (hep : Arithmetic.LevelSeven.maxWronskianRatio D w s = w (s 1 / s 3) * w (lam D s) ^ 7)
      (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : w (s 1 * nonnegativeMaxNonnegative D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) :
    w (gam_3 D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14 ∧
      w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3 := by
  have hNeInProof := aevalElim_16.ne
  have hA : maxCoordinateValuation w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (hNeInProof 3)
  have hμ : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hw1 : w (s 1) = w (s 1 / s 3) * maxCoordinateValuation w s := by
    rw [map_div₀, h3s, div_mul_cancel₀ _ hA]
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have h13 : w (s 1) ≤ w (s 3) :=
    by rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have valuationAlgebraMap_5 : CondSuccCondition D w s := ⟨hnn, hcan, lt_of_lt_of_le hcan h13⟩
  have hjs : Arithmetic.LevelSeven.maxNonnegative D w δ s = w (s 1 / s 3) ^ 2 * maxCoordinateValuation w s ^ 7 * w (nonnegativeMaxNonnegative D δ s) ^ 7 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_pos valuationAlgebraMap_5, Fin.prod_univ_four, map_mul, map_pow, map_mul, map_mul, map_mul, hw0, hw1,
      h2s, h3s]
    field_simp
  have key : w (s 1 / s 3) * maxCoordinateValuation w s ^ 2 * w (nonnegativeMaxNonnegative D δ s) ^ 2 = Θ * w (lam D s) ^ 2 := by
    rw [map_div₀, map_mul, hw1] at hΘ
    calc w (s 1 / s 3) * maxCoordinateValuation w s ^ 2 * w (nonnegativeMaxNonnegative D δ s) ^ 2
        = (w (s 1 / s 3) * maxCoordinateValuation w s * w (nonnegativeMaxNonnegative D δ s) / w (lam D s)) ^ 2 / w (s 1 / s 3) *
            w (lam D s) ^ 2 := by field_simp
      _ = Θ * w (s 1 / s 3) / w (s 1 / s 3) * w (lam D s) ^ 2 := by rw [hΘ]
      _ = Θ * w (lam D s) ^ 2 := by field_simp
  have hArithmeticEqLam : Arithmetic.LevelSeven.dEqAdd D w δ s = Θ ^ 28 * w (lam D s) ^ 98 := by
    rw [hCardLeR, hscImpl, hep, hjs]
    calc (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 6 *
          (w (s 1 / s 3) ^ 2 * maxCoordinateValuation w s ^ 7 * w (nonnegativeMaxNonnegative D δ s) ^ 7) ^ 8
        = (w (s 1 / s 3) * maxCoordinateValuation w s ^ 2 * w (nonnegativeMaxNonnegative D δ s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by
          field_simp
      _ = (Θ * w (lam D s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by rw [key]
      _ = Θ ^ 28 * w (lam D s) ^ 98 := by field_simp
  have hμ0 : 0 < w (s 1 / s 3) := zero_lt_iff.2 hμ
  constructor
  · have hE := hq (gam_3 D δ q s / s 0) (Or.inl ⟨valuationAlgebraMap_5, rfl⟩)
    have hnuImpl : isUnitIffEval w s (gam_3 D δ q s / s 0) = (w (gam_3 D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 := by
      unfold isUnitIffEval
      rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
        map_mul, hw0, hw1, h2s, h3s]
      field_simp
    rw [hnuImpl, hArithmeticEqLam] at hE
    have hEImpl : (w (gam_3 D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      refine le_of_le_of_eq hE ?_
      field_simp
    have h7 := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 hEImpl
    rw [div_le_iff₀ (pow_pos hμ0 4)] at h7
    refine le_of_le_of_eq h7 ?_
    field_simp
  · rw [hscImpl, hep, hArithmeticEqLam] at hlast
    have hβ : w ((s 0 + s 1) / s 3) = w (s 0 + s 1) / maxCoordinateValuation w s := by rw [map_div₀, h3s]
    have hl' : (w ((s 0 + s 1) / s 3) ^ 7 / w (s 1 / s 3) ^ 3 * w (lam D s) ^ 14) ^ 7 <
        (Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      rw [hβ]
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlast ?_)
      · field_simp
      · field_simp
    have h7 := lt_of_pow_lt_pow_left₀ 7 zero_le' hl'
    have h8Impl := lt_of_mul_lt_mul_right' h7
    rwa [div_lt_iff₀ (pow_pos hμ0 3)] at h8Impl

theorem powLeMax_63 (μ L T β J O H Θ c : Γ) (hμ0 : μ ≠ 0) (hμ1 : μ ≤ 1)
    (hL0Impl : L ≠ 0) (hAddOrderOfEqN : T < L)
    (hI : μ * L * T ≤ max H (β ^ 2 * max (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O))))
    (hJImpl : β * O ≤ max (μ * T) (β * L)) (hK : H ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14)
    (hβ : β ^ 7 < Θ ^ 4 * μ ^ 3) (hΘ : β ^ 2 * J ^ 2 = Θ * μ * L ^ 2) (hLe_150 : Θ ≤ μ) :
    T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
  have hμp : 0 < μ := zero_lt_iff.2 hμ0
  have hLp : 0 < L := zero_lt_iff.2 hL0Impl
  have hA : μ * T ≤ β ^ 2 * L → T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    have h1 : (μ * T) ^ 7 ≤ (β ^ 2 * L) ^ 7 := pow_le_pow_left₀ zero_le' h 7
    have h2 : (β ^ 7) ^ 2 ≤ (Θ ^ 4 * μ ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hβ.le 2
    have h3 : Θ ^ 8 * μ ^ 6 ≤ Θ ^ 7 * μ ^ 7 := by
      have := mul_le_mul_right hLe_150 (Θ ^ 7 * μ ^ 6)
      rw [pow_succ Θ 7, pow_succ μ 6]
      calc Θ ^ 7 * Θ * μ ^ 6 = Θ ^ 7 * μ ^ 6 * Θ := mul_right_comm _ _ _
        _ ≤ Θ ^ 7 * μ ^ 6 * μ := this
        _ = Θ ^ 7 * (μ ^ 6 * μ) := mul_assoc _ _ _
    have h4 : μ ^ 7 * T ^ 7 ≤ μ ^ 7 * (Θ ^ 7 * L ^ 7) := by
      calc μ ^ 7 * T ^ 7 = (μ * T) ^ 7 := (mul_pow _ _ _).symm
        _ ≤ (β ^ 2 * L) ^ 7 := h1
        _ = (β ^ 7) ^ 2 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (Θ ^ 4 * μ ^ 3) ^ 2 * L ^ 7 := mul_le_mul_left h2 _
        _ = Θ ^ 8 * μ ^ 6 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Θ ^ 7 * μ ^ 7 * L ^ 7 := mul_le_mul_left h3 _
        _ = μ ^ 7 * (Θ ^ 7 * L ^ 7) := by rw [mul_comm (Θ ^ 7), mul_assoc]
    have h5 := (mul_le_mul_iff_right₀ (pow_pos hμp 7)).1 h4
    exact h5.trans (mul_le_mul_left (le_max_right _ _) _)
  have hL2 : μ * L * T ≤ β ^ 2 * L ^ 2 →
      T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    apply hA
    apply (mul_le_mul_iff_right₀ hLp).1
    calc L * (μ * T) = μ * L * T := by ac_rfl
      _ ≤ β ^ 2 * L ^ 2 := h
      _ = L * (β ^ 2 * L) := by rw [pow_two L]; ac_rfl
  have hAddBound_15 : β < 1 := by
    have h7 : β ^ 7 < 1 := by
      calc β ^ 7 < Θ ^ 4 * μ ^ 3 := hβ
        _ ≤ 1 * 1 := mul_le_mul' (pow_le_one₀ zero_le' (hLe_150.trans hμ1))
            (pow_le_one₀ zero_le' hμ1)
        _ = 1 := one_mul 1
    by_contra hc
    exact absurd (one_le_pow₀ (not_lt.1 hc) : 1 ≤ β ^ 7) (not_le.2 h7)
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT, zero_pow (by norm_num)]
    exact zero_le'
  have hPowEqPolynomial : 0 < T := zero_lt_iff.2 hT
  rcases le_max_iff.1 hI with hH | hM
  · refine le_trans ?_ (mul_le_mul_left (le_max_left _ _) _)
    have h1 : (μ * L * T) ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 :=
      (pow_le_pow_left₀ zero_le' hH 7).trans hK
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμp 3)]
    apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos hμp 4) (pow_pos hLp 7))).1
    calc T ^ 7 * μ ^ 3 * (μ ^ 4 * L ^ 7) = (μ * L * T) ^ 7 := by
          rw [mul_pow, mul_pow, show μ ^ 7 = μ ^ 3 * μ ^ 4 by rw [← pow_add]]
          simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 := h1
      _ = c ^ 7 * Θ ^ 4 * L ^ 7 * (μ ^ 4 * L ^ 7) := by
          rw [show L ^ 14 = L ^ 7 * L ^ 7 by rw [← pow_add]]
          ac_rfl
  rcases max_choice (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O)) with h | h <;> rw [h] at hM
  · rcases max_choice (J ^ 2) (O ^ 2) with h' | h' <;> rw [h'] at hM
    · rw [hΘ] at hM
      have h1 : μ * L * T ≤ μ * L * (Θ * L) := by
        calc μ * L * T ≤ Θ * μ * L ^ 2 := hM
          _ = μ * L * (Θ * L) := by rw [pow_two]; ac_rfl
      have hT' := (mul_le_mul_iff_right₀ (mul_pos hμp hLp)).1 h1
      calc T ^ 7 ≤ (Θ * L) ^ 7 := pow_le_pow_left₀ zero_le' hT' 7
        _ = Θ ^ 7 * L ^ 7 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · rcases le_max_iff.1 hJImpl with hO | hO
      · exfalso
        have h1 : μ * T * L ≤ μ * T * (μ * T) := by
          calc μ * T * L = μ * L * T := mul_right_comm _ _ _
            _ ≤ β ^ 2 * O ^ 2 := hM
            _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ (μ * T) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
            _ = μ * T * (μ * T) := pow_two _
        have h2 := (mul_le_mul_iff_right₀ (mul_pos hμp hPowEqPolynomial)).1 h1
        have h3 : μ * T ≤ T := mul_le_of_le_one_left' hμ1
        exact lt_irrefl L ((h2.trans h3).trans_lt hAddOrderOfEqN)
      · apply hL2
        calc μ * L * T ≤ β ^ 2 * O ^ 2 := hM
          _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
          _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
  · rcases max_choice (L ^ 2) (L * O) with h' | h' <;> rw [h'] at hM
    · exact hL2 hM
    · have hBlockSizeEqLeTrans : μ * T ≤ β * (β * O) := by
        apply (mul_le_mul_iff_right₀ hLp).1
        calc L * (μ * T) = μ * L * T := by ac_rfl
          _ ≤ β ^ 2 * (L * O) := hM
          _ = L * (β * (β * O)) := by rw [pow_two]; ac_rfl
      rcases le_max_iff.1 hJImpl with hO | hO
      · exfalso
        have h1 : μ * T ≤ β * (μ * T) := hBlockSizeEqLeTrans.trans (mul_le_mul_right hO β)
        have h2 : β * (μ * T) < μ * T := mul_lt_of_lt_one_left (mul_pos hμp hPowEqPolynomial) hAddBound_15
        exact lt_irrefl _ (h1.trans_lt h2)
      · apply hA
        calc μ * T ≤ β * (β * O) := hBlockSizeEqLeTrans
          _ ≤ β * (β * L) := mul_le_mul_right hO β
          _ = β ^ 2 * L := by rw [pow_two, mul_assoc]

theorem powLeMax_37 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2 : w 2 < 1)
    (h01Impl : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hL : w (lam D s) ≠ 0)
    (hT : w (subringIdentity D (s 0 / s 1)) < w (lam D s))
    (hI : w (s 1 / s 3) * w (lam D s) * w (subringIdentity D (s 0 / s 1)) ≤ max (w (gam_3 D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (jjImpl D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (subringIdentity D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (subringIdentity D ((s 0 + s 1) / s 3))))))
    (hJImpl : w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (subringIdentity D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s))) (Θ : Γ)
    (hK : w (gam_3 D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14)
    (hβ : w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3)
    (hΘ : w (s 1 * nonnegativeMaxNonnegative D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) (hLe_150 : Θ ≤ w (s 1 / s 3)) :
    w (s 0 / s 1 * tA D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have hNeInProof := aevalElim_16.ne
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hNeInProof i)
  have hs1 : s 1 ≠ 0 := hNeInProof 1
  have hEquivIdentity : s 3 ≠ 0 := hNeInProof 3
  have hlam : lam D s ≠ 0 := (Valuation.ne_zero_iff w).1 hL
  have hs0 : w (s 0) = w (s 1) := by
    apply le_antisymm h01Impl
    have e : s 1 = (s 0 + s 1) - s 0 := by ring
    have hm : w (s 1) ≤ max (w (s 0 + s 1)) (w (s 0)) := by
      rw [e]
      conv_rhs => rw [← e]
      exact Valuation.map_sub _ _ _
    rcases le_max_iff.1 hm with h | h
    · exact absurd h (not_le.2 hcan)
    · exact h
  have hμ0 : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs1 hEquivIdentity)
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    have hA : 0 < maxCoordinateValuation w s := by rw [← h3s]; exact zero_lt_iff.2 (hw 3)
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have hAddOrderOfEqN : w (subringIdentity D (s 0 / s 1)) < w (lam D s) := hT
  have hJ' : w ((s 0 + s 1) / s 3) * w (subringIdentity D ((s 0 + s 1) / s 3)) ≤
      max (w (s 1 / s 3) * w (subringIdentity D (s 0 / s 1))) (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
    have hb : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero (aevalElim_16.off 0 1 (by decide)) hEquivIdentity
    have e : (s 0 + s 1) / s 3 * subringIdentity D ((s 0 + s 1) / s 3) = D ((s 0 + s 1) / s 3) := by
      unfold subringIdentity
      exact mul_div_cancel₀ _ hb
    rw [← map_mul, e]
    exact hJImpl
  have hCarrierBound : w ((s 0 + s 1) / s 3) ^ 2 * w (jjImpl D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2 =
      Θ * w (s 1 / s 3) * w (lam D s) ^ 2 := by
    have e : s 1 * nonnegativeMaxNonnegative D δ s / lam D s =
        (s 0 + s 1) / s 3 * jjImpl D δ (s 1 / s 3) ((s 0 + s 1) / s 3) / lam D s := by
      unfold nonnegativeMaxNonnegative
      field_simp
    rw [e, map_div₀, map_mul, div_pow, div_eq_iff (pow_ne_zero 2 hL), mul_pow] at hΘ
    exact hΘ
  have hgoal : w (s 0 / s 1 * tA D s ^ 7) = w (subringIdentity D (s 0 / s 1)) ^ 7 / w (lam D s) ^ 7 := by
    rw [map_mul, map_pow, map_div₀ w (s 0), hs0, div_self (hw 1), one_mul, tA, map_div₀,
      div_pow]
  rw [hgoal, div_le_iff₀ (pow_pos (zero_lt_iff.2 hL) 7)]
  exact powLeMax_63 _ _ _ _ _ _ _ Θ (w 2) hμ0 hμ1 hL hAddOrderOfEqN hI hJ' hK hβ hCarrierBound hLe_150



theorem subringIdentityLtLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (h2 : w 2 < 1)
    (h01Impl : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : Arithmetic.LevelSeven.pairedWronskianRatio D w s < smallerPairValuationRatio w s ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w s) :
    w (subringIdentity D (s 0 / s 1)) < w (lam D s) := by
  have hNeInProof := aevalElim_16.ne
  obtain ⟨hscImpl, -, hMapDivIdentity, -⟩ := lamIdentity_112 D w s aevalElim_16 h2 h01Impl h2s h3s
  obtain ⟨hep, -, -⟩ := arithmeticEqLam D w s aevalElim_16 h2 h01Impl h2s h3s hnn
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have hα : w (s 0 / s 3) = w (s 1 / s 3) := by rw [map_div₀, map_div₀, hw0]
  have hArithmeticEqLeMaxLeft : pp D w s 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w s := le_max_left _ _
  have h := lt_of_le_of_lt hArithmeticEqLeMaxLeft hnn
  rw [hMapDivIdentity, hscImpl, hep, hα] at h
  have hA : 0 < maxCoordinateValuation w s := by rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNeInProof 3))
  have hμ0 : 0 < w (s 1 / s 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero (hNeInProof 1) (hNeInProof 3)))
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h' : w (s 1 / s 3) ^ 2 * w (subringIdentity D (s 0 / s 1)) ^ 7 <
      w (s 1 / s 3) ^ 2 * (w (s 1 / s 3) * w (lam D s) ^ 7) := by
    simpa only [pow_two] using h
  have h7 := (mul_lt_mul_iff_right₀ (pow_pos hμ0 2)).1 h'
  exact aLtB_10 (h7.trans_le (mul_le_of_le_one_left' hμ1))

theorem arithmeticIdentity_12 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hS : EquivPermCondition_2) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q)
    (σ : Perm (Fin 4)) (finrankLog_3 : SubmoduleCondition D w δ q u)
    (hq : ∀ (τ : Perm (Fin 4)) E, GamEquivCondition D w δ q (u ∘ τ) E → isUnitIffEval w (u ∘ τ) E ≤ w 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D w δ u) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) ∧ SubmoduleCondition D w δ q (u ∘ σ) ∧
    (∀ E, GamEquivCondition D w δ q (u ∘ σ) E → isUnitIffEval w (u ∘ σ) E ≤ w 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ σ)) ∧
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u ∧ maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  have hR : Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ σ) = Arithmetic.LevelSeven.dEqAdd D w δ u := (hS K F D u hu w δ q h2 hap hfr).2.1 σ
  refine ⟨arithmeticLevelSeven_14 hu σ, fun τ E hE => ?_, fun E hE => ?_,
    arithmeticIdentity_24 D w u σ, unfoldLeAntisymmEq_8 w u σ⟩
  · rw [hR]; exact finrankLog_3 (σ * τ) E hE
  · rw [hR]; exact hq σ E hE

theorem bEqArithmetic {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (b : Fin 4 → F)
    (hb : b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)]) :
    ∃ σ : Perm (Fin 4), b = u ∘ σ ∧ Arithmetic.LevelSeven.pairedWronskianRatio D w b = Arithmetic.LevelSeven.pairedWronskianRatio D w u ∧ w (b 0) ≤ w (b 1) ∧
      w (b 2 + b 3) = w (u 0 + u 1) ∧ w (lam D b) = w (lam D (sumIdentityUnfoldEq w u)) := by
  obtain ⟨π, hπ, hPowBound_94, hPowBound_93⟩ := existsPerm_3 w u
  obtain ⟨hSubNeSubNeZero, hAddEqValuation_3, hArithmeticEqLeMaxLeft, hLeMaxRightIdentity_25⟩ := unfoldEquivLe w u
  have hArithmeticStrictBound : Arithmetic.LevelSeven.pairedWronskianRatio D w (sumIdentityUnfoldEq w u) = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [hπ, unfoldEqInProof_53, unfoldEqInProof_53]
    rcases hPowBound_94 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hPowBound_93 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp only [a, b, c, d, unfoldInvDivEq_5 D w u 1 0,
        unfoldInvDivEq_5 D w u 3 2]
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hAddIdentity_157 : sumIdentityUnfoldEq w u 0 + sumIdentityUnfoldEq w u 1 = u 0 + u 1 := by
    rcases hSubNeSubNeZero with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  have hAddEqValuation_8 : sumIdentityUnfoldEq w u 2 + sumIdentityUnfoldEq w u 3 = u 2 + u 3 := by
    rcases hAddEqValuation_3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨π, hπ, hArithmeticStrictBound, hArithmeticEqLeMaxLeft, ?_, rfl⟩
    rw [hAddEqValuation_8, hsum, Valuation.map_neg]
  · set ρ : Perm (Fin 4) := swap 0 2 * swap 1 3 with hρ
    have valuationCondition_95 : existsFrameFlat (sumIdentityUnfoldEq w u) = sumIdentityUnfoldEq w u ∘ ρ := by
      funext i
      fin_cases i <;> rfl
    have hNeInProof := (arithmeticLevelSeven_14 hu π).ne
    rw [← hπ] at hNeInProof
    refine ⟨π * ρ, by rw [valuationCondition_95, hπ]; rfl, ?_, hLeMaxRightIdentity_25, ?_, ?_⟩
    · have valuationInProof_90 : ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 1 := by rw [hρ]; decide
      obtain ⟨e0, e1, e2, e3Impl⟩ := valuationInProof_90
      rw [valuationCondition_95, ← hArithmeticStrictBound]
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [unfoldEqInProof_53, unfoldEqInProof_53, e0, e1, e2,                           e3Impl]
      exact max_comm _ _
    · show w (sumIdentityUnfoldEq w u 0 + sumIdentityUnfoldEq w u 1) = _
      rw [hAddIdentity_157]
    · rw [placeMaxPrimrecSucc.lamIdentity_61 D _ (hNeInProof 1) (hNeInProof 3), Valuation.map_neg]

theorem powLeMax_55 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F)
    (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D s) (hS : EquivPermCondition_2) (hTi : FilterConditionLogBoundCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (hfr : BoundMaxOfFnData w δ q) (submoduleCondition_70 : SubmoduleCondition D w δ q s) (hArithmeticStrictBound : Arithmetic.LevelSeven.pairedWronskianRatio D w s < Arithmetic.LevelSeven.maxWronskianRatio D w s)
    (hqS : ∀ E, GamEquivCondition D w δ q s E → isUnitIffEval w s E ≤ w 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D w δ s)
    (h01Impl : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = maxCoordinateValuation w s) (h3s : w (s 3) = maxCoordinateValuation w s)
    (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : if w (s 0 + s 1) < w (s 1) then
      w (s 1 * nonnegativeMaxNonnegative D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3) else w (s 1 / s 3) = Θ)
    (hLe_150 : Θ ≤ w (s 1 / s 3)) (hTBound_3 : Θ < 1) :
    w (s 0 / s 1 * tA D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have hNeInProof := aevalElim_16.ne
  obtain ⟨coefficientNormInProof, hT2Impl, coefficientNormMvPolynomial⟩ := hTi K F D s aevalElim_16 w δ q h2 hap hfr submoduleCondition_70 hArithmeticStrictBound
  obtain ⟨hep, hscImpl, hB⟩ := arithmeticEqLam D w s aevalElim_16 h2 h01Impl h2s h3s coefficientNormInProof
  split_ifs at hΘ with hcan
  · have h13 : w (s 1) ≤ w (s 3) := by
      rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
    have valuationAlgebraMap_5 : CondSuccCondition D w s := ⟨hArithmeticStrictBound, hcan, lt_of_lt_of_le hcan h13⟩
    obtain ⟨hR, -, -, hlast⟩ := coefficientNormMvPolynomial valuationAlgebraMap_5
    obtain ⟨hK1, hK2⟩ := gamLeLam D w δ q s aevalElim_16 h2 h01Impl h2s h3s
      hcan hArithmeticStrictBound hR hlast hqS hscImpl hep hL Θ hΘ
    have hI := lamLeMax_2 D w δ q hap hfr s aevalElim_16 h2 h01Impl h2s h3s hcan
    have hJImpl := addLeMax_49 D w s aevalElim_16 h2 h01Impl h2s h3s hcan
    have hT := subringIdentityLtLam D w s aevalElim_16 h2 h01Impl h2s h3s hcan coefficientNormInProof
    exact powLeMax_37 D w δ q s aevalElim_16 h2 h01Impl h2s h3s hcan hL hT hI hJImpl Θ hK1 hK2 hΘ hLe_150
  · subst hΘ
    have h1 : w (s 1) < maxCoordinateValuation w s := by
      have hA : 0 < maxCoordinateValuation w s := by
        rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNeInProof 3))
      have := hTBound_3
      rwa [map_div₀, h3s, div_lt_one₀ hA] at this
    by_cases hT : w (subringIdentity D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)
    · exact le_trans (powBoundInProof_1713 D w s h01Impl hNeInProof hL hT) (le_max_right _ _)
    · replace hT := not_le.1 hT
      have valuationAlgebraMap_5 : ¬ CondSuccCondition D w s := fun h => hcan h.2.1
      obtain ⟨-, hR⟩ := hT2Impl valuationAlgebraMap_5
      have hz := (hS K F D s aevalElim_16 w δ q h2 hap hfr).2.2 hArithmeticStrictBound
      have hJImpl := powLeLam_13 D w δ s aevalElim_16 h2 h01Impl h1 h2s h3s valuationAlgebraMap_5 hz hR hscImpl hep hL
      have hsmImpl := swapLtLam D w δ q hap hfr s aevalElim_16 h2 h01Impl h1 h2s h3s hT hB hJImpl
      exact le_trans (powBoundInProof_1771 D w δ q s aevalElim_16 h2 h01Impl h1 h2s h3s hcan hT hsmImpl hqS hR hscImpl
        hep) (le_max_left _ _)


theorem maxIdentity_158 : placeMax → submonoidEnd_2 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), PermArithmeticCondition D w δ q u L Θ → ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (b 3) = maxCoordinateValuation w b →
      w (b 0 / b 1 * tA D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3bImpl
  obtain ⟨hsum, depInProof_131⟩ := lamEqMul_5 hG K F D u hu w δ q L Θ h
  obtain ⟨hLe_150, hΘ⟩ := depInProof_131 b hb h3bImpl
  obtain ⟨h2, hap, hfr, finrankLog_3, hq, hnn, hL, hL0Impl, -, -, -, -, hTBound_3⟩ := h
  have hS : EquivPermCondition_2 := hG.1.2.1
  have hTi : FilterConditionLogBoundCondition := hG.1.2.2.2.2.2
  obtain ⟨σ, hσ, nonnegativeInProof_10, hb01, hnnInProof_2, hLogEqBy_24⟩ := bEqArithmetic D w u hu b hb
  subst hσ
  obtain ⟨hBallIdentity_4, hSymbol_71, hqb, detFinThree_15, hDetFinThree_7⟩ :=
    arithmeticIdentity_12 D w δ q u hu hS h2 hap hfr σ finrankLog_3 hq
  have h2b : w ((u ∘ σ) 2) = maxCoordinateValuation w (u ∘ σ) := by
    have hlt : w ((u ∘ σ) 2 + (u ∘ σ) 3) < w (-((u ∘ σ) 3)) := by
      rw [hnnInProof_2, Valuation.map_neg, h3bImpl, hDetFinThree_7]; exact hsum
    have e : (u ∘ σ) 2 = ((u ∘ σ) 2 + (u ∘ σ) 3) + -((u ∘ σ) 3) := by ring
    rw [e, w.map_add_eq_of_lt_right hlt, Valuation.map_neg, h3bImpl]
  have hArithmeticStrictBound : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) < Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) := by rw [nonnegativeInProof_10, detFinThree_15]; exact hnn
  exact powLeMax_55 D w δ q (u ∘ σ) hBallIdentity_4 hS hTi h2 hap hfr hSymbol_71 hArithmeticStrictBound hqb hb01 h2b h3bImpl
    (by rw [hLogEqBy_24, hL]; exact hL0Impl) Θ hΘ hLe_150 hTBound_3

theorem addNegCancelValuationLe_6 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [add_neg_cancel, placeMaxPrimrecSucc.valueEqZero_1444 h, Valuation.map_neg, map_one,
    max_self, mul_one, Nat.cast_ofNat] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (placeMaxPrimrecSucc.oneMulMapOneLe h)

theorem subLeSubringIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    {g x : F} (hg : g ≠ 0) (hx : x ≠ 0) :
    w (jjImpl D δ g (-x) - jjImpl D δ g x) ≤ w (subringIdentity D g) := by
  have h2 : (2 : F) ≠ 0 := fun e => hw2Impl (by rw [e, map_zero])
  have hm : w (δ (-x) + δ x - x * δ (-1)) ≤ w 2 * w x := by
    have := h.mul (-1) x
    rw [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul, neg_one_mul, neg_one_mul,
      sub_neg_eq_add] at this
    exact this
  have e : jjImpl D δ g (-x) - jjImpl D δ g x =
      ((δ (-x) + δ x - x * δ (-1)) / x + δ (-1)) * subringIdentity D g / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.map_neg]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl), map_mul, mul_comm (w (subringIdentity D g))]
  refine mul_le_mul' ?_ le_rfl
  refine (w.map_add _ _).trans (max_le ?_ (addNegCancelValuationLe_6 h))
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]
  exact hm

theorem mulLeSubringIdentity_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    {r k : F} (hr : r ≠ 0) (hk : k ≠ 0) :
    w (jjImpl D δ (r * k) k - jjImpl D δ r k) ≤ w (subringIdentity D k) := by
  have hm := placeMaxPrimrecSucc.symbolLeSubringIdentity D h hr hk hk
  rw [placeMaxPrimrecSucc.symbolEqZero, sub_zero] at hm
  have e : jjImpl D δ (r * k) k - jjImpl D δ r k = (symbol D δ (r * k) k - symbol D δ r k) / 2 := by
    unfold jjImpl; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl), mul_comm (w (subringIdentity D k))]
  exact hm

theorem powLeMax_74 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hq : BoundMaxOfFnData w δ q) {g k : F}
    (hg : g ≠ 0) (hk : k ≠ 0) :
    w (jjImpl D δ g k) ^ 2 ≤ max (w (natDegreeIdentity D δ q g k)) (max (w (subringIdentity D g)) (w (subringIdentity D k)) ^ 2) := by
  have hq1Impl : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := fun y hy => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hy) 2)]
    exact hq.bound y
  have e : jjImpl D δ g k ^ 2 = natDegreeIdentity D δ q g k - (q g / g ^ 2 * subringIdentity D k ^ 2 +
      q k / k ^ 2 * subringIdentity D g ^ 2 + subringIdentity D g * subringIdentity D k) := by
    unfold natDegreeIdentity; ring
  have hM1 : w (subringIdentity D g) ≤ max (w (subringIdentity D g)) (w (subringIdentity D k)) := le_max_left _ _
  have hM2 : w (subringIdentity D k) ≤ max (w (subringIdentity D g)) (w (subringIdentity D k)) := le_max_right _ _
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (hq1Impl g hg) (pow_le_pow_left' hM2 2)).trans_eq (one_mul _)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (hq1Impl k hk) (pow_le_pow_left' hM1 2)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hM1 hM2

theorem powLeMax_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ)
    (hfr : BoundMaxOfFnData w δ q) (hw2Impl : w 2 ≠ 0) {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) :
    w (jjImpl D δ r x) ^ 2 ≤ max (w (natDegreeIdentity D δ q (r * -x) (-x)))
      (max (w (subringIdentity D r)) (w (subringIdentity D x)) ^ 2) := by
  set M := max (w (subringIdentity D r)) (w (subringIdentity D x)) with hMdefImpl
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : subringIdentity D (-x) = subringIdentity D x := by unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
  have hf := powLeMax_74 D hfr (mul_ne_zero hr hnx) hnx
  have hM : max (w (subringIdentity D (r * -x))) (w (subringIdentity D (-x))) ≤ M := by
    rw [placeMaxPrimrecSucc.subringIdentityIdentity_105 D hr hnx, hom]
    exact max_le ((w.map_add _ _).trans le_rfl) (le_max_right _ _)
  have singleIdentity := mulLeSubringIdentity_5 D h hw2Impl hr hnx
  rw [hom] at singleIdentity
  have evalIdentity := subLeSubringIdentity_2 D h hw2Impl hr hx
  have e : jjImpl D δ r x = jjImpl D δ (r * -x) (-x) - (jjImpl D δ (r * -x) (-x) - jjImpl D δ r (-x)) -
      (jjImpl D δ r (-x) - jjImpl D δ r x) := by ring
  have h1 : w (jjImpl D δ r x) ≤ max (w (jjImpl D δ (r * -x) (-x))) M := by
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le (le_max_left _ _) ?_)) ?_)
    · exact le_max_of_le_right (singleIdentity.trans (le_max_right _ _))
    · exact le_max_of_le_right (evalIdentity.trans (le_max_left _ _))
  rcases le_max_iff.1 h1 with h2 | h2
  · exact (pow_le_pow_left' h2 2).trans (hf.trans (max_le_max le_rfl (pow_le_pow_left' hM 2)))
  · exact le_max_of_le_right (pow_le_pow_left' h2 2)

theorem subringIdentityBound_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    {Θ : Γ} {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) (hg : 1 + r ≠ 0) (hl : subringIdentity D x ≠ 0)
    (hr1 : w r = 1) (hg1 : w (1 + r) ≤ 1) (hΘ : Θ ≤ w x)
    (h5 : w ((1 + r) * x * jjImpl D δ x ((1 + r) * x) / subringIdentity D x) ^ 2 = Θ * w x) :
    w (jjImpl D δ r x) ≤ w (subringIdentity D x) := by
  have h2 : (2 : F) ≠ 0 := fun e => hw2Impl (by rw [e, map_zero])
  have valuationInProof_86 : w (subringIdentity D x) ≠ 0 := (Valuation.ne_zero_iff w).2 hl
  have hxw : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  set l := w (subringIdentity D x) with starInProof_9
  set J := w (jjImpl D δ x ((1 + r) * x)) with hJdef
  set g := w (1 + r) with hgdef
  have mvPolynomialInProof_12 : (g * J) ^ 2 * w x ^ 2 = Θ * w x * l ^ 2 := by
    rw [← h5, map_div₀, map_mul, map_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 valuationInProof_86)]
    simp only [mul_pow]
    rw [mul_right_comm]
  have hY : (g * J) ^ 2 * w x ^ 2 ≤ l ^ 2 * w x ^ 2 := by
    rw [mvPolynomialInProof_12, sq (w x), mul_comm (l ^ 2)]
    exact mul_le_mul' (mul_le_mul' hΘ le_rfl) le_rfl
  have hA : g * J ≤ l := by
    have := (mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hxw) 2)).1 hY
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have e1 : r * symbol D δ r x =
      (1 + r) * symbol D δ (1 + r) x + (δ r - δ (1 + r)) * subringIdentity D x := by
    have hD : D (1 + r) = D r := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
    unfold symbol subringIdentity
    rw [hD]
    field_simp
    ring
  have hd : w (δ r - δ (1 + r)) ≤ w 2 := by
    have ha := h.add 1 r
    rw [Nat.cast_ofNat, map_one, hr1, max_self, mul_one] at ha
    have e : δ r - δ (1 + r) = -(δ (1 + r) - δ 1 - δ r) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact ha) (placeMaxPrimrecSucc.oneMulMapOneLe h)
  have e2 := placeMaxPrimrecSucc.symbolLeSubringIdentity D h hg hx hx
  rw [placeMaxPrimrecSucc.symbolEqZero, sub_zero] at e2
  have e3Impl : symbol D δ ((1 + r) * x) x = -(2 * jjImpl D δ x ((1 + r) * x)) := by
    rw [placeMaxPrimrecSucc.symbolIdentity_14 D δ ((1 + r) * x) x]
    unfold jjImpl
    rw [mul_div_cancel₀ _ h2]
  have e4 : r * symbol D δ r x = -((1 + r) * (symbol D δ ((1 + r) * x) x - symbol D δ (1 + r) x))
      + (1 + r) * -(2 * jjImpl D δ x ((1 + r) * x)) + (δ r - δ (1 + r)) * subringIdentity D x := by
    rw [e1, ← e3Impl]; ring
  have hS : w (symbol D δ r x) ≤ w 2 * l := by
    have e5 : w (r * symbol D δ r x) = w (symbol D δ r x) := by rw [map_mul, hr1, one_mul]
    rw [← e5, e4]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Valuation.map_neg, map_mul]
      exact (mul_le_mul' hg1 e2).trans_eq (one_mul _)
    · rw [map_mul, Valuation.map_neg, map_mul]
      calc g * (w 2 * J) = w 2 * (g * J) := by rw [mul_left_comm]
        _ ≤ w 2 * l := mul_le_mul' le_rfl hA
    · rw [map_mul]
      exact mul_le_mul' hd le_rfl
  unfold jjImpl
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl), mul_comm]
  exact hS

theorem powLeMax_36 {a J l t H two : Γ} (hl : l ≠ 0)
    (hJImpl : (J * l) ^ 2 ≤ max H ((l * max 1 t) ^ 2))
    (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * l ^ 14) (hT : a ^ 2 * t ^ 14 ≤ two ^ 7) :
    a ^ 2 * J ^ 14 ≤ max (two ^ 7) (a ^ 2) := by
  have hAlgebraMapNeZero : 0 < l ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rcases le_max_iff.1 hJImpl with h | h
  · refine le_max_of_le_left ?_
    rw [← mul_le_mul_iff_left₀ hAlgebraMapNeZero]
    calc a ^ 2 * J ^ 14 * l ^ 14 = a ^ 2 * ((J * l) ^ 2) ^ 7 := by
          rw [← pow_mul, mul_pow, mul_assoc]
      _ ≤ a ^ 2 * H ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ ≤ two ^ 7 * l ^ 14 := hH
  · have hJlImpl : J ≤ max 1 t := by
      have h' := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h
      rw [mul_comm l] at h'
      exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 hl)).1 h'
    rcases le_max_iff.1 hJlImpl with h1 | h1
    · exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h1 14)).trans_eq (mul_one _))
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' h1 14)).trans hT)

theorem subringIdentity_55 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (subringInProof_4 : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 2 * b 0 * b 1 * b 3) ^ 2 * (subringInProof_4 / b 2) ^ 7 / b 2) =
      w (b 0 / b 1) ^ 2 * w (b 1 / b 3) ^ 4 * w subringInProof_4 ^ 7 := by
  have e : (b 2 * b 0 * b 1 * b 3) ^ 2 * (subringInProof_4 / b 2) ^ 7 / b 2 =
      (b 0 / b 1) ^ 2 * (b 1 / b 3) ^ 4 * (b 3 / b 2) ^ 6 * subringInProof_4 ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem permIdentity_6 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], ∃ τ : Perm (Fin 4), b = u ∘ τ := by
  intro b hb
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), sumIdentityUnfoldEq w u = u ∘ τ :=
    ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) * (if w (u 3) < w (u 2) then swap 2 3 else 1),
      by unfold sumIdentityUnfoldEq; rw [Perm.coe_mul]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨τ, hτ⟩
  · refine ⟨τ * (swap 0 2 * swap 1 3), ?_⟩
    rw [placeMaxPrimrecSucc.finCasesEq_25, hτ, Perm.coe_mul, Perm.coe_mul]
    funext i
    fin_cases i <;> rfl

theorem memConsNotMemNilMem {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (b 0) ≤ w (b 1) := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · unfold sumIdentityUnfoldEq
    split_ifs with h1 h2
    · exact h1.le
    · exact h1.le
    · exact not_lt.1 h1
    · exact not_lt.1 h1
  · show w (sumIdentityUnfoldEq w u 2) ≤ w (sumIdentityUnfoldEq w u 3)
    unfold sumIdentityUnfoldEq
    split_ifs <;> first | exact le_of_lt (by assumption) | exact not_lt.1 (by assumption)

theorem lamEqL_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (L : Γ)
    (hL : w (lam D (sumIdentityUnfoldEq w u)) = L) : ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (lam D b) = L := by
  intro b hb
  obtain ⟨τ, hτ⟩ := permIdentity_6 w u (sumIdentityUnfoldEq w u) (by simp)
  have hs : ∀ i, sumIdentityUnfoldEq w u i ≠ 0 := fun i => by rw [hτ]; exact hu _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hL
  · rw [← hL]
    show w (subringIdentity D (sumIdentityUnfoldEq w u 3 / sumIdentityUnfoldEq w u 1)) = w (subringIdentity D (sumIdentityUnfoldEq w u 1 / sumIdentityUnfoldEq w u 3))
    rw [← inv_div, placeMaxPrimrecSucc.subringIdentityIdentity_165 D (div_ne_zero (hs 1) (hs 3)),
      Valuation.map_neg]

theorem unfoldSymbolEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring

theorem powIdentity_979 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (E : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0) =
      w (b 0 / b 1) * w (b 1 / b 3) ^ 3 * w E ^ 7 := by
  have e : (b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0 =
      b 0 / b 1 * (b 1 / b 3) ^ 3 * (b 3 / b 2) ^ 5 * E ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
    try ring
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem powLeTwo {a t L H E Θ two : Γ} (ha : a ≤ 1) (hΘ : Θ ≤ 1) (hFrameIdentity_4 : Θ ≠ 0)
    (hl : L ≠ 0) (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * L ^ 14)
    (hn : (a * Θ ^ 3 * E ^ 7) ^ 7 ≤ two ^ 49 * (Θ ^ 28 * L ^ 98))
    (hs : t * L ^ 2 ≤ max E (a * Θ * H)) : a * t ^ 7 ≤ two ^ 7 := by
  have hn1 : a * Θ ^ 3 * E ^ 7 ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show two ^ 49 * (Θ ^ 28 * L ^ 98) = (two ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hE : a * E ^ 7 ≤ two ^ 7 * L ^ 14 := by
    have h3 : (0 : Γ) < Θ ^ 3 := zero_lt_iff.2 (pow_ne_zero 3 hFrameIdentity_4)
    rw [← mul_le_mul_iff_left₀ h3]
    calc a * E ^ 7 * Θ ^ 3 = a * Θ ^ 3 * E ^ 7 := mul_right_comm _ _ _
      _ ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := hn1
      _ = two ^ 7 * L ^ 14 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3]; ac_rfl
      _ ≤ two ^ 7 * L ^ 14 * Θ ^ 3 := mul_le_of_le_one_right' hΘ
  have hAlgebraMapNeZero : 0 < L ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rw [← mul_le_mul_iff_left₀ hAlgebraMapNeZero]
  have e : a * t ^ 7 * L ^ 14 = a * (t * L ^ 2) ^ 7 := by
    rw [mul_pow, ← pow_mul, mul_assoc]
  rw [e]
  rcases le_max_iff.1 hs with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hE
  · calc a * (t * L ^ 2) ^ 7 ≤ a * (a * Θ * H) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ = a * a ^ 7 * Θ ^ 7 * H ^ 7 := by rw [mul_pow, mul_pow]; ac_rfl
      _ = a ^ 6 * a ^ 2 * Θ ^ 7 * H ^ 7 := by rw [← pow_succ', ← pow_add]
      _ = (a ^ 6 * Θ ^ 7) * (a ^ 2 * H ^ 7) := by ac_rfl
      _ ≤ 1 * (two ^ 7 * L ^ 14) :=
        mul_le_mul' (mul_le_one' (pow_le_one' ha 6) (pow_le_one' hΘ 7)) hH
      _ = two ^ 7 * L ^ 14 := one_mul _

theorem mulLtA {A B C : Γ} (hB : B ≤ 1) (hC : C < 1) (hA : A ≠ 0) :
    C * (A * B) < A := by
  calc C * (A * B) ≤ C * A := mul_le_mul' le_rfl (mul_le_of_le_one_right' hB)
    _ < 1 * A := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hA)).2 hC
    _ = A := one_mul A

theorem mvPolynomialLeMax_11 (hG : placeMax) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : PermArithmeticCondition D w δ q u L Θ) {b : Fin 4 → F}
    (hb : b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)]) (h3 : w (b 3) = maxCoordinateValuation w b)
    (hc : ¬ w (b 0 + b 1) < w (b 1)) :
    w ((b 0 / b 1) ^ 2 * mvPolynomialInProof_56 D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  have depInProof_131 := (lamEqMul_5 hG K F D u hu w δ q L Θ h).2 b hb h3
  obtain ⟨h21, hap, hfr, -, hnuImpl, -, hL, hL0Impl, -, hCardLeR, hFrameIdentity_4, -, hOneStrictBound_2⟩ := id h
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 ofMulPow_2
  obtain ⟨τ, hτ⟩ := permIdentity_6 w u b hb
  have complexInProof_10 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hSortEqMvPolynomial := memConsNotMemNilMem w u b hb
  have hlam := lamEqL_5 D w u hu.ne L hL b hb
  have valuationInProof_86 : w (subringIdentity D (b 1 / b 3)) = L := hlam
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (complexInProof_10 1) (complexInProof_10 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (complexInProof_10 0) (complexInProof_10 1)
  rw [if_neg hc] at depInProof_131
  have hμ := depInProof_131.2
  have hValuationDistinct_51 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (complexInProof_10 3)
  have hByIdentity_679 : w (b 1) < w (b 3) := by
    have : w (b 1 / b 3) < 1 := hμ ▸ hOneStrictBound_2
    rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 hValuationDistinct_51)] at this
  have h01Impl : w (b 0 + b 1) = w (b 1) :=
    le_antisymm ((w.map_add _ _).trans (max_le hSortEqMvPolynomial le_rfl)) (not_lt.1 hc)
  have h23 : w (b 2) = w (b 3) := by
    apply placeMaxPrimrecSucc.ltTrichotomyMapAddEqOfLtLeftEq w (a := b 3) (b := b 2)
    rw [show b 3 + b 2 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, h01Impl]
    exact hByIdentity_679
  have hLtOfLeOfLtIdentity_7 : w (b 0) < w (b 2) := h23 ▸ lt_of_le_of_lt hSortEqMvPolynomial hByIdentity_679
  have hPowEqBy_22 : w (b 1) < w (b 2) := h23 ▸ hByIdentity_679
  set c : Perm (Fin 4) := swap 0 1 * swap 0 2 with hCEqAdd
  set v := b ∘ ⇑c with hvdef
  have hv0Impl : v 0 = b 2 := rfl
  have hv1 : v 1 = b 0 := rfl
  have hv2Impl : v 2 = b 1 := rfl
  have hOneIdentity_14 : v 3 = b 3 := rfl
  have hσ : u ∘ ⇑(τ * c) = v := by rw [Perm.coe_mul, hvdef, hτ]; rfl
  have valuationAlgebraMap_5 : ∀ i, ¬ CondSuccCondition D w (toFunInvFun i v) := by
    intro i hN
    obtain ⟨-, h1, h2⟩ := hN
    fin_cases i
    · change w (b 2 + b 0) < w (b 0) at h1
      rw [w.map_add_eq_of_lt_left hLtOfLeOfLtIdentity_7] at h1
      exact absurd (h1.trans hLtOfLeOfLtIdentity_7) (lt_irrefl _)
    · change w (b 2 + b 1) < w (b 1) at h1
      rw [w.map_add_eq_of_lt_left hPowEqBy_22] at h1
      exact absurd (h1.trans hPowEqBy_22) (lt_irrefl _)
    · change w (b 2 + b 3) < w (b 0) at h2
      rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, h01Impl]
        at h2
      exact absurd (lt_of_le_of_lt hSortEqMvPolynomial h2) (lt_irrefl _)
  have hfull : w (v 0) = maxCoordinateValuation w v := by
    rw [hv0Impl, hvdef, placeMaxPrimrecSucc.unfoldLeAntisymmEq_36 w b c c.surjective, ← h3, h23]
  have hIs : GamEquivCondition D w δ q v (prodMemF D δ q v / v 0) := Or.inr ⟨valuationAlgebraMap_5, Or.inl ⟨hfull, rfl⟩⟩
  have hn := hnuImpl (τ * c) (prodMemF D δ q v / v 0) (by rw [hσ]; exact hIs)
  rw [hσ, hCardLeR] at hn
  unfold isUnitIffEval prodMemF at hn
  rw [Fin.prod_univ_four, hv0Impl, hv1, hv2Impl, hOneIdentity_14, subringIdentity_55 w b complexInProof_10 _ h23, hμ] at hn
  set H := w (natDegreeIdentity D δ q (-b 0 / b 3) (-b 1 / b 3)) with hPInProof_3
  have hn' : w (b 0 / b 1) ^ 2 * Θ ^ 4 * H ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show w 2 ^ 49 * (Θ ^ 28 * L ^ 98) = (w 2 ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hH : w (b 0 / b 1) ^ 2 * H ^ 7 ≤ w 2 ^ 7 * L ^ 14 := by
    rw [mul_right_comm _ (Θ ^ 4), mul_right_comm (w 2 ^ 7)] at hn'
    exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 (pow_ne_zero 4 hFrameIdentity_4))).1 hn'
  have hj := powLeMax_68 D hap hfr hw2Impl hr hx
  have singleIdentity : b 0 / b 1 * -(b 1 / b 3) = -b 0 / b 3 := by field_simp [complexInProof_10 1]
  rw [singleIdentity, ← neg_div] at hj
  have hα : w (subringIdentity D (b 0 / b 1)) = w (tA D b) * L := by
    unfold tA; rw [map_div₀, hlam, div_mul_cancel₀ _ hL0Impl]
  have hM : max (w (subringIdentity D (b 0 / b 1))) (w (subringIdentity D (b 1 / b 3))) ≤ L * max 1 (w (tA D b)) := by
    have hl' : w (subringIdentity D (b 1 / b 3)) = L := hlam
    rw [hα, hl', mul_comm (w (tA D b))]
    exact max_le ((mul_le_mul' le_rfl (le_max_right _ _)))
      ((mul_le_mul' le_rfl (le_max_left _ _)).trans_eq' (mul_one _))
  have hJImpl : (w (mvPolynomialInProof_56 D δ b) * L) ^ 2 ≤ max H ((L * max 1 (w (tA D b))) ^ 2) := by
    have e : w (mvPolynomialInProof_56 D δ b) * L = w (jjImpl D δ (b 0 / b 1) (b 1 / b 3)) := by
      unfold mvPolynomialInProof_56; rw [map_div₀, hlam, div_mul_cancel₀ _ hL0Impl]
    rw [e]
    exact hj.trans (max_le_max le_rfl (pow_le_pow_left' hM 2))
  have ha1Impl : w (b 0 / b 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (complexInProof_10 1))]; exact hSortEqMvPolynomial
  rw [map_mul, map_pow, map_pow]
  by_cases ht1Impl : 1 < w (tA D b)
  swap
  ·
    have e : max 1 (w (tA D b)) = max (1 : Γ) 0 := by
      rw [max_eq_left (not_lt.1 ht1Impl), max_eq_left zero_le']
    rw [e] at hJImpl
    have hT0Impl : w (b 0 / b 1) ^ 2 * (0 : Γ) ^ 14 ≤ w 2 ^ 7 := by
      rw [zero_pow (by norm_num), mul_zero]; exact zero_le'
    exact powLeMax_36 hL0Impl hJImpl hH hT0Impl
  have hBlockTriangularEqBy : L < w (subringIdentity D (b 0 / b 1)) := by
    rw [hα]
    calc L = 1 * L := (one_mul L).symm
      _ < w (tA D b) * L := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hL0Impl)).2 ht1Impl
  have hSubringIdentityNeLtOfLeOfLt : w (subringIdentity D (b 0 / b 1)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hBlockTriangularEqBy)
  have hs : b 2 / b 3 = -1 - b 1 / b 3 - b 0 / b 1 * (b 1 / b 3) := by
    field_simp [complexInProof_10 1, complexInProof_10 3]
    first
      | linear_combination hsum
      | linear_combination -hsum
      | linear_combination b 3 * hsum
      | linear_combination -(b 3 * hsum)
  have hDx : D (b 1 / b 3) = subringIdentity D (b 1 / b 3) * (b 1 / b 3) := by
    unfold subringIdentity; rw [div_mul_cancel₀ _ hx]
  have hDr : D (b 0 / b 1) = subringIdentity D (b 0 / b 1) * (b 0 / b 1) := by
    unfold subringIdentity; rw [div_mul_cancel₀ _ hr]
  have eD : D (b 2 / b 3) = -(subringIdentity D (b 1 / b 3) * (b 1 / b 3)) -
      (b 0 / b 1 * (subringIdentity D (b 1 / b 3) * (b 1 / b 3)) +
        b 1 / b 3 * (subringIdentity D (b 0 / b 1) * (b 0 / b 1))) := by
    rw [hs, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, hDx, hDr]
    simp only [smul_eq_mul]
    ring
  have hMapDivIdentity_3 : w (b 2 / b 3) = 1 := by rw [map_div₀, h23, div_self hValuationDistinct_51]
  have hXBound : w (b 1 / b 3) = Θ := hμ
  have hLeTransIdentity_52 : Θ ≤ 1 := hOneStrictBound_2.le
  have hβ : w (subringIdentity D (b 2 / b 3)) < w (subringIdentity D (b 0 / b 1)) := by
    have hxl : w (subringIdentity D (b 1 / b 3) * (b 1 / b 3)) < w (subringIdentity D (b 0 / b 1)) := by
      rw [map_mul, valuationInProof_86, hXBound]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hLeTransIdentity_52) hBlockTriangularEqBy
    have eβ : w (subringIdentity D (b 2 / b 3)) = w (D (b 2 / b 3)) := by
      unfold subringIdentity; rw [map_div₀, hMapDivIdentity_3, div_one]
    rw [eβ, eD]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hxl
    · refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ha1Impl) hxl
      · rw [map_mul, map_mul, hXBound]
        exact mulLtA ha1Impl hOneStrictBound_2 hSubringIdentityNeLtOfLeOfLt
  have hgam : w (gam D b) = w (subringIdentity D (b 0 / b 1)) := by
    unfold gam; exact w.map_add_eq_of_lt_left hβ
  have hDistIdentity_7 : ∀ i, ¬ CondSuccCondition D w (toFunInvFun i b) := by
    intro i hN
    obtain ⟨-, h1, -⟩ := hN
    fin_cases i
    · change w (b 0 + b 1) < w (b 1) at h1
      exact hc h1
    · change w (b 0 + b 2) < w (b 2) at h1
      rw [w.map_add_eq_of_lt_right hLtOfLeOfLtIdentity_7] at h1
      exact lt_irrefl _ h1
    · change w (b 0 + b 3) < w (b 3) at h1
      rw [w.map_add_eq_of_lt_right (h23 ▸ hLtOfLeOfLtIdentity_7)] at h1
      exact lt_irrefl _ h1
  set X := prodMemF D δ q (b ∘ swap 0 2) with hAlgebraMapEqEval
  have hInrMvPolynomial : w X = H := by
    rw [hAlgebraMapEqEval, hPInProof_3]
    unfold prodMemF
    rw [unfoldSymbolEq_3]
    rfl
  set E' := b 0 * X / b 2 + subringIdentity D (b 1 / b 3) * gam D b with matrixDep_18
  have hPowIdentity_148 : GamEquivCondition D w δ q b (b 0 * X / b 2 ^ 2 + subringIdentity D (b 1 / b 3) * gam D b / b 2) :=
    Or.inr ⟨hDistIdentity_7, Or.inr ⟨h3 ▸ lt_of_le_of_lt hSortEqMvPolynomial hByIdentity_679, h23.trans h3, h3, rfl⟩⟩
  have hn2 := hnuImpl τ _ (by rw [← hτ]; exact hPowIdentity_148)
  rw [← hτ, hCardLeR] at hn2
  have cardInProof_2 : b 0 * X / b 2 ^ 2 + subringIdentity D (b 1 / b 3) * gam D b / b 2 = E' / b 2 := by
    rw [matrixDep_18]; field_simp [complexInProof_10 2]; try ring
  unfold isUnitIffEval at hn2
  rw [cardInProof_2, Fin.prod_univ_four, powIdentity_979 w b complexInProof_10 _ h23, hXBound] at hn2
  have hsplit : w (tA D b) * L ^ 2 ≤ max (w E') (w (b 0 / b 1) * Θ * H) := by
    have e1 : subringIdentity D (b 1 / b 3) * gam D b = E' - b 0 * X / b 2 := by rw [matrixDep_18]; ring
    have e2 : w (subringIdentity D (b 1 / b 3) * gam D b) = w (tA D b) * L ^ 2 := by
      rw [map_mul, hgam, hα, valuationInProof_86, sq]; ac_rfl
    have e3Impl : w (b 0 * X / b 2) = w (b 0 / b 1) * Θ * H := by
      have e : b 0 * X / b 2 = b 0 / b 1 * (b 1 / b 3) * (b 3 / b 2) * X := by
        field_simp [complexInProof_10 1, complexInProof_10 2, complexInProof_10 3]
        try ring
      have e4 : w (b 3 / b 2) = 1 := by
        rw [map_div₀, h23, div_self hValuationDistinct_51]
      rw [e, map_mul, map_mul, map_mul, e4, mul_one, hXBound, hInrMvPolynomial]
    rw [← e2, e1, ← e3Impl]
    exact w.map_sub _ _
  have hLe_56 := powLeTwo ha1Impl hLeTransIdentity_52 hFrameIdentity_4 hL0Impl hH hn2 hsplit
  have hT : w (b 0 / b 1) ^ 2 * w (tA D b) ^ 14 ≤ w 2 ^ 7 := by
    have hTwoEqPowLeOne : w 2 ^ 7 ≤ 1 := pow_le_one' h21.le 7
    calc w (b 0 / b 1) ^ 2 * w (tA D b) ^ 14 = (w (b 0 / b 1) * w (tA D b) ^ 7) ^ 2 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (w 2 ^ 7) ^ 2 := pow_le_pow_left' hLe_56 2
      _ = w 2 ^ 7 * w 2 ^ 7 := sq _
      _ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl hTwoEqPowLeOne
      _ = w 2 ^ 7 := mul_one _
  exact powLeMax_36 hL0Impl hJImpl hH hT

theorem mvPolynomialIdentity_638 : placeMax → submonoidEnd_2 fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), PermArithmeticCondition D w δ q u L Θ → ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], w (b 3) = maxCoordinateValuation w b →
      w ((b 0 / b 1) ^ 2 * mvPolynomialInProof_56 D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have depInProof_131 := (lamEqMul_5 hG K F D u hu w δ q L Θ h).2 b hb h3
  have hP := maxIdentity_158 hG K F D u hu w δ q L Θ h b hb h3
  obtain ⟨h21, hap, hfr, -, hnuImpl, -, hL, hL0Impl, -, hCardLeR, hFrameIdentity_4, -, hTBound_3⟩ := id h
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 ofMulPow_2
  obtain ⟨τ, hτ⟩ := permIdentity_6 w u b hb
  have complexInProof_10 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hoff : b 0 + b 1 ≠ 0 := by
    rw [hτ]; exact hu.off _ _ (fun e => absurd (τ.injective e) (by decide))
  have hSortEqMvPolynomial := memConsNotMemNilMem w u b hb
  have hb1 := complexInProof_10 1
  have coeffInProof_53 := complexInProof_10 3
  have hlam := lamEqL_5 D w u hu.ne L hL b hb
  have hl : subringIdentity D (b 1 / b 3) ≠ 0 := fun e => hL0Impl (by rw [← hlam]; unfold lam; rw [e, map_zero])
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (complexInProof_10 1) (complexInProof_10 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (complexInProof_10 0) (complexInProof_10 1)
  by_cases hc : w (b 0 + b 1) < w (b 1)
  ·
    rw [if_pos hc] at depInProof_131
    refine placeMaxPrimrecSucc.mvPolynomialLeMax_8 b ?_
    have hg : 1 + b 0 / b 1 ≠ 0 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by rw [add_div, div_self (complexInProof_10 1), add_comm]]
      exact div_ne_zero hoff (complexInProof_10 1)
    have e5 : b 1 * nonnegativeMaxNonnegative D δ b / lam D b = (1 + b 0 / b 1) * (b 1 / b 3) *
        jjImpl D δ (b 1 / b 3) ((1 + b 0 / b 1) * (b 1 / b 3)) / subringIdentity D (b 1 / b 3) := by
      rw [show (1 + b 0 / b 1) * (b 1 / b 3) = (b 0 + b 1) / b 3 by field_simp; try ring]
      unfold nonnegativeMaxNonnegative lam
      field_simp
      try ring
    have hr1 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, placeMaxPrimrecSucc.ltTrichotomyMapAddEqOfLtLeftEq w (a := b 1) (b := b 0)
        (by rw [add_comm]; exact hc), div_self ((Valuation.ne_zero_iff w).2 (complexInProof_10 1))]
    have hg1 : w (1 + b 0 / b 1) ≤ 1 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by
          rw [add_div, div_self (complexInProof_10 1), add_comm], map_div₀,
        div_le_one₀ ((Valuation.pos_iff w).2 (complexInProof_10 1))]
      exact hc.le
    have hj := subringIdentityBound_22 D hap hw2Impl hr hx hg hl hr1 hg1 depInProof_131.1 (e5 ▸ depInProof_131.2)
    unfold mvPolynomialInProof_56 lam
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hl)]
    exact hj
  ·
    exact mvPolynomialLeMax_11 hG hu h hb h3 hc

theorem oneInProof_4 (hG : placeMax) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : PermArithmeticCondition D w δ q u L Θ) : One D w δ u L Θ := by
  obtain ⟨hs, depInProof_131⟩ := lamEqMul_5 hG K F D u hu w δ q L Θ h
  have h2 := maxIdentity_81 hG K F D u hu w δ q L Θ h
  have h3 := maxIdentity_158 hG K F D u hu w δ q L Θ h
  have h4 := mvPolynomialIdentity_638 hG K F D u hu w δ q L Θ h
  have hallImpl : ∀ b ∈ [sumIdentityUnfoldEq w u, existsFrameFlat (sumIdentityUnfoldEq w u)], SubDegLowFlagData D w δ b Θ := fun b hb h3bImpl =>
    ⟨(depInProof_131 b hb h3bImpl).1, h2 b hb h3bImpl, h3 b hb h3bImpl, h4 b hb h3bImpl, (depInProof_131 b hb h3bImpl).2⟩
  exact ⟨h.2.2.2.2.2.2.1, hs, hallImpl _ (by simp), hallImpl _ (by simp)⟩

theorem lNePrimrecSucc (hG : placeMax) (hQ : PrimCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (isIntegralInProof_181 : PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : Arithmetic.LevelSeven.algebraMapIdentity u ⊆ B)
    (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
    (hz : ∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) :
    ∃ L, L ≠ 0 ∧ primrecSucc L = 0 ∧ ∀ y, (C.S y).finsuppStrictBound (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) = L ∧
      ∀ d, (C.S y).w d (lam D (sumIdentityUnfoldEq ((C.S y).w d) u)) = L := by
  have hI := lamIdentity_124 hG hQ K F D u hu isIntegralInProof_181 B hB C hz
  have hJImpl := primrecSuccNonneg_46 hG hQ K F D u hu isIntegralInProof_181 B hB C hz
  have hNeInProof : ∀ y, lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u) ≠ 0 := by
    intro y h0
    obtain ⟨q0, hq0Impl⟩ := (placeMaxPrimrecSucc.permLeArithmetic hG hQ K F D u hu isIntegralInProof_181 B hB C y).1
    have hlowImpl := ((placeMaxPrimrecSucc.permLeArithmetic hG hQ K F D u hu isIntegralInProof_181 B hB C y).2 q0 hq0Impl).1
    have hsmImpl : (C.S y).finsuppStrictBound 2 < 1 := by simpa using (C.S y).small
    have hH := subringIdentityEqLam hG K F D u hu (C.S y).finsuppStrictBound (C.S y).δ0 q0 hsmImpl (C.S y).subgroupEquivIdentity hq0Impl hlowImpl (hz y).1
    exact hH.1 (by rw [h0, map_zero])
  have hK := rootIdentity_9 C (fun y => lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) hNeInProof
    (fun y d hd => hJImpl y d hd) (fun y d y' d' he => hI.2 y d y' d' he)
  refine ⟨(C.S C.root).finsuppStrictBound (lam D (sumIdentityUnfoldEq (C.S C.root).finsuppStrictBound u)),
    (Valuation.ne_zero_iff _).mpr (hNeInProof C.root), (C.S C.root).hPrimrecSuccEqZero _, fun y => ?_⟩
  have hc : (C.S y).finsuppStrictBound (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) =
      (C.S C.root).finsuppStrictBound (lam D (sumIdentityUnfoldEq (C.S C.root).finsuppStrictBound u)) :=
    aEqB_117 _ _ ((Valuation.ne_zero_iff _).mpr (hNeInProof y))
      ((Valuation.ne_zero_iff _).mpr (hNeInProof C.root)) (hK y).1
      (((C.S y).hPrimrecSuccEqZero _).trans ((C.S C.root).hPrimrecSuccEqZero _).symm)
  refine ⟨hc, fun d => ?_⟩
  rw [← hI.1 y d, ← hc]
  exact aEqB_117 _ _ ((Valuation.ne_zero_iff _).mpr (hNeInProof y))
    ((Valuation.ne_zero_iff _).mpr (hNeInProof y)) ((C.S y).size d _)
    (((hK y).2 d).trans ((C.S y).hPrimrecSuccEqZero _).symm)

theorem arithmeticStrictBound_21 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ x, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u → ∀ y,
      Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C x hx y
  have hstepImpl : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S a).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S a).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S a).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S a).w e) u) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S b).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S b).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S b).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact arithmeticStrictBound_5 hG hQ arithmeticLevelSeven_35 isIntegralInProof_181 hB C b e' (arithmeticStrictBound_8 arithmeticLevelSeven_35.ne C hE (ha.2 e))
  have hTendstoEqProdMkNhds : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S a).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S a).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S a).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S a).w e) u) →
      (Arithmetic.LevelSeven.pairedWronskianRatio D (C.S b).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S b).finsuppStrictBound u ∧
        ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S b).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact hstepImpl _ _ hbc ih
  have hback : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx : Arithmetic.LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u ∧
      ∀ e, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S x).w e) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S x).w e) u := by
    refine ⟨hx, fun e => ?_⟩
    have := arithmeticStrictBound_13 (C.S x) e arithmeticLevelSeven_35.ne 1 (by simpa using hx)
    simpa using this
  have primeInProof_32 := hTendstoEqProdMkNhds x C.root (hback x (C.conn x)) hPx
  exact hTendstoEqProdMkNhds C.root y (C.conn y) primeInProof_32

theorem lamNePrimrecSucc : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → primrecSucc L = 0 → (∀ y, (C.S y).finsuppStrictBound (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) = L ∧
      ∀ d, (C.S y).w d (lam D (sumIdentityUnfoldEq ((C.S y).w d) u)) = L) →
    ∃ X, X ≠ 0 ∧ primrecSucc X = 0 ∧ X < L ^ 98 ∧ ∀ y, Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u = X := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hz L hL hIcoMembership_2 basisInProof_18
  have hQ' := hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C
  obtain ⟨X, hXv⟩ := hQ'.1.1
  obtain ⟨t, hBt, -⟩ := C.levelSeven C.root
  obtain ⟨d⟩ := placeMaxPrimrecSucc.dirInProof_3 (C.S C.root) hBt.1
  have hBA := placeMaxPrimrecSucc.dirEqArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C C.root d
  have hX : X ≠ 0 := by rw [← hXv C.root]; exact hBA.2
  have hClosedBallMembership : primrecSucc X = 0 := by
    have hodd : primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S C.root).w d) ((C.S C.root).δ d) u) = 0 :=
      hQ'.1.2 C.root |>.1 d
    rw [← hXv C.root, ← hBA.1]; exact hodd
  refine ⟨X, hX, hClosedBallMembership, ?_, hXv⟩
  have htwo := placeMaxPrimrecSucc.constMapOfNatEq_2 (C.S C.root) d
  have hsmImpl : (C.S C.root).w d 2 < 1 := by rw [htwo]; simpa using (C.S C.root).small
  have hBC := (placeMaxPrimrecSucc.permGt_2 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C C.root d).1
  have hnn := (hz C.root).2 d
  have hH := subringIdentityEqLam hG K F D u arithmeticLevelSeven_35 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    hsmImpl ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hT := hG.1.2.2.2.2.2 K F D u arithmeticLevelSeven_35 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    hsmImpl ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hep := hH.2.2.1
  rw [(basisInProof_18 C.root).2 d] at hep
  have hslImpl := (maxBound_63 ((C.S C.root).w d) u (arithmeticLevelSeven_35.ne 0)).1
  rw [← hXv C.root, ← hBA.1]
  have frameInProof_24 : L ^ 7 ≠ 0 := pow_ne_zero 7 hL
  have hLogEqLogLeSubOneOfPos_4 : (L ^ 7) ^ 14 = L ^ 98 := by rw [← pow_mul]
  by_cases hN : CondSuccCondition D ((C.S C.root).w d) u
  · obtain ⟨hR, hjs, -⟩ := hT.2.2 hN
    rw [hR, ← hLogEqLogLeSubOneOfPos_4]
    set s := smallerPairValuationRatio ((C.S C.root).w d) u
    set e := Arithmetic.LevelSeven.maxWronskianRatio D ((C.S C.root).w d) u
    have constantZeroNumberField : s * e ≠ 0 := fun h0 => by rw [h0] at hjs; exact not_lt.2 zero_le hjs
    have h1 : (s * e) ^ 6 * Arithmetic.LevelSeven.maxNonnegative D ((C.S C.root).w d) ((C.S C.root).δ d) u ^ 8 <
        (s * e) ^ 14 := by
      rw [show (s * e) ^ 14 = (s * e) ^ 6 * (s * e) ^ (7 + 1) by rw [← pow_add]]
      exact mulStrictBound_48 (pow_ne_zero 6 constantZeroNumberField) (powStrictBound_96 hjs 7)
    refine lt_of_lt_of_le h1 (pow_le_pow_left' ?_ 14)
    rw [hep]
    calc s * (s * L ^ 7) ≤ 1 * (1 * L ^ 7) := by gcongr
      _ = L ^ 7 := by rw [one_mul, one_mul]
  · obtain ⟨hs1, hR⟩ := hT.2.1 hN
    rw [hR, ← hLogEqLogLeSubOneOfPos_4, hep]
    set s := smallerPairValuationRatio ((C.S C.root).w d) u
    have h1 : s * (s * L ^ 7) < L ^ 7 :=
      calc s * (s * L ^ 7) ≤ 1 * (s * L ^ 7) := by gcongr
        _ = s * L ^ 7 := one_mul _
        _ < L ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.2 frameInProof_24) hs1
    have := powStrictBound_96 h1 13
    exact this

theorem lamNePrimrecSucc_2 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → primrecSucc L = 0 → (∀ y, (C.S y).finsuppStrictBound (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) = L ∧
      ∀ d, (C.S y).w d (lam D (sumIdentityUnfoldEq ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ Θ < 1 ∧ ∀ y, Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hz L hL hIcoMembership_2 basisInProof_18
  obtain ⟨X, hX, hClosedBallMembership, hAddEqLtDivMulAdd, hXv⟩ := lamNePrimrecSucc hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hz L hL hIcoMembership_2 basisInProof_18
  obtain ⟨Θ, hΘ, hPrimrecSuccEqZero_11, hLogEqBy_41, -⟩ := mBound_28 hX hL hClosedBallMembership hIcoMembership_2
  refine ⟨Θ, hΘ, hPrimrecSuccEqZero_11, ?_, fun y => by rw [hXv y, hLogEqBy_41]⟩
  by_contra hc
  have h1 : (1 : Γ) ≤ Θ ^ 28 := by
    have := pow_le_pow_left' (not_lt.1 hc) 28
    rwa [one_pow] at this
  have h2 : L ^ 98 ≤ X := by
    rw [hLogEqBy_41]
    calc L ^ 98 = 1 * L ^ 98 := (one_mul _).symm
      _ ≤ Θ ^ 28 * L ^ 98 := mul_le_mul' h1 le_rfl
  exact absurd hAddEqLtDivMulAdd (not_lt.2 h2)

theorem powBoundInProof_1436 {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 7 ≤ Θ ^ 4 * L ^ 7) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 7) ^ 2 := by rw [← pow_mul]
    _ ≤ (Θ ^ 4 * L ^ 7) ^ 2 := pow_le_pow_left₀ zero_le h 2
    _ = (Θ ^ 4) ^ 2 * L ^ 14 := by rw [mul_pow, ← pow_mul L]
    _ ≤ Θ ^ 4 * L ^ 14 :=
      mul_le_mul' (by rw [sq]; exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hΘ)) le_rfl

theorem powBoundInProof_979 {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 2 = Θ * L ^ 2) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 2) ^ 7 := by rw [← pow_mul]
    _ = Θ ^ 7 * L ^ 14 := by rw [h, mul_pow, ← pow_mul]
    _ ≤ Θ ^ 4 * L ^ 14 := mul_le_mul' (pow_le_pow_right_of_le_one' hΘ (by norm_num)) le_rfl

theorem powBoundInProof_1935 {t y Θ L : Γ} (h : y ^ 14 ≤ Θ ^ 4 * L ^ 14) :
    (t * y ^ 2) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  calc (t * y ^ 2) ^ 7 = t ^ 7 * y ^ 14 := by rw [mul_pow, ← pow_mul]
    _ ≤ t ^ 7 * (Θ ^ 4 * L ^ 14) := mul_le_mul' le_rfl h
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by rw [← pow_mul L, mul_assoc]

theorem powBoundInProof_1940 {t b x Θ L : Γ} (hb : b ^ 7 ≤ Θ ^ 4) (hx : x ^ 7 ≤ Θ ^ 4 * L ^ 7)
    (hΘ : Θ ≤ 1) : (t * (b * L * x)) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  have h4 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hΘ
  calc (t * (b * L * x)) ^ 7 = t ^ 7 * b ^ 7 * L ^ 7 * x ^ 7 := by simp only [mul_pow]; ac_rfl
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (Θ ^ 4 * L ^ 7) := by gcongr
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (1 * L ^ 7) := by gcongr
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
      rw [one_mul, mul_assoc (t ^ 7 * Θ ^ 4), ← pow_add, ← pow_mul]

theorem unfoldEqInProof_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity
  rw [unfoldSymbolIdentityEq D δ g h]
  ring

theorem sizeBound_27 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (frob : BoundMaxOfFnData w δ q) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (natDegreeIdentity D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hPowEqBy_67 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact frob.bound g
  have subringMonomial : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact frob.bound h
  have hInrIdentity_4 : w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have monoMvPolynomial : w (subringIdentity D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have onePointValuationBound : w (subringIdentity D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold natDegreeIdentity
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hInrIdentity_4 2
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q g / g ^ 2) * w (subringIdentity D h) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' hPowEqBy_67 (by rw [sq]; exact mul_le_mul' onePointValuationBound onePointValuationBound)
      _ = _ := one_mul _
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q h / h ^ 2) * w (subringIdentity D g) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' subringMonomial (by rw [sq]; exact mul_le_mul' monoMvPolynomial monoMvPolynomial)
      _ = _ := one_mul _
  · rw [map_mul, sq]; exact mul_le_mul' monoMvPolynomial onePointValuationBound

theorem maxBound_167 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (degreeEqPow : IsHomogeneousSubalgebraCondition 2 w δ) (hw2Impl : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (jjImpl D δ (1 / x) k) ≤ max (w (jjImpl D δ x k)) (w (subringIdentity D k)) := by
  have a := addLeSubringIdentity_3 D degreeEqPow hw2Impl hx hk
  have e : jjImpl D δ (1 / x) k = (jjImpl D δ x k + jjImpl D δ (1 / x) k) - jjImpl D δ x k := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (le_max_of_le_right a) (le_max_left _ _))

theorem powLeM_3 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a + b) ^ 7 ≤ M := by
  refine (pow_le_pow_left₀ zero_le (w.map_add a b) 7).trans ?_
  rcases le_total (w a) (w b) with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem powLeM_9 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a - b) ^ 7 ≤ M := by
  rw [sub_eq_add_neg]
  exact powLeM_3 ha (by rw [Valuation.map_neg]; exact hb)

theorem maxLeK {c x y K : Γ} {n : ℕ} (hx : (c * x) ^ n ≤ K) (hy : (c * y) ^ n ≤ K) :
    (c * max x y) ^ n ≤ K := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem gamEqSubringIdentity_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) :
    gam D b * (((b 0 + b 1) / b 3 + -b 1 / b 3) * (1 + (b 0 + b 1) / b 3)) =
      (b 0 + b 1) / b 3 * ((1 + 2 * ((b 0 + b 1) / b 3) + -b 1 / b 3) *
        subringIdentity D ((b 0 + b 1) / b 3) - (1 + (b 0 + b 1) / b 3) * subringIdentity D (-b 1 / b 3)) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hsum
  have hAddDistinct_8 : b 0 + b 1 + b 3 ≠ 0 := by
    intro h; apply h2; rw [e2, h, neg_zero]
  unfold gam
  rw [placeMaxPrimrecSucc.subringIdentityIdentity_154 D h0 h1, placeMaxPrimrecSucc.subringIdentityIdentity_154 D h2 h3,
    placeMaxPrimrecSucc.subringIdentityIdentity_154 D hs0 h3, neg_div, subringIdentityIdentity_78,
    placeMaxPrimrecSucc.subringIdentityIdentity_154 D h1 h3]
  rw [e2]
  unfold subringIdentity
  simp only [map_neg, map_add]
  field_simp
  ring

theorem addEqSubmoduleZMod {F : Type} [Field F] {β U a l g hcoordEach NumberFieldLamCondition submoduleZMod_4 Yv : F} (hU : U ≠ 0)
    (hg : g * ((β + U) * (1 + β)) = β * ((1 + 2 * β + U) * a - (1 + β) * l))
    (hX : submoduleZMod_4 = β ^ 2 * hcoordEach + β * l * (a - l))
    (hY : Yv = (β / U) ^ 2 * NumberFieldLamCondition + β / U * -l * ((a - l) - -l)) :
    l * g * ((β + U) * (1 + β)) = submoduleZMod_4 - U ^ 2 * Yv - 2 * (β ^ 2 * hcoordEach) +
      β ^ 2 * (NumberFieldLamCondition + hcoordEach - l ^ 2) + 2 * (β * l * (β * a)) := by
  rw [show l * g * ((β + U) * (1 + β)) = l * (g * ((β + U) * (1 + β))) by ring, hg, hX, hY]
  field_simp
  ring

theorem gamEqSubringIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) (h1b : 1 + (s 0 + s 1) / s 3 ≠ 0) :
    gam_3 D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * natDegreeIdentity D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
      (s 0 + s 1) / s 3 * subringIdentity D (-s 1 / s 3) * (subringIdentity D ((s 0 + s 1) / s 3) - subringIdentity D (-s 1 / s 3)) := by
  unfold gam_3; dsimp only
  exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)

theorem subringIdentityLeMax_14 (hG : placeMax) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (degreeEqPow : IsHomogeneousSubalgebraCondition 2 w δ) (frob : BoundMaxOfFnData w δ q)
    {U β : F} (hU : U ≠ 0) (hβ : β ≠ 0) :
    w (natDegreeIdentity D δ q (1 / U) (β / U) + natDegreeIdentity D δ q U β - subringIdentity D U ^ 2) ≤
      w 2 * max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) ^ 2 := by
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 memComplSingletonIff
  have primeFactorsInProof_7 := hG.1.1.2.1 K F D u hu w δ q h2 degreeEqPow frob
  have hiU : 1 / U ≠ 0 := one_div_ne_zero hU
  have hSubringIdentityIdentity_17 : subringIdentity D (1 / U) = -subringIdentity D U := by
    rw [one_div]; exact placeMaxPrimrecSucc.subringIdentityIdentity_165 D hU
  have wi : w (subringIdentity D (1 / U)) = w (subringIdentity D U) := by rw [hSubringIdentityIdentity_17, Valuation.map_neg]
  have prodApply : w (jjImpl D δ U β) ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    le_max_left _ _
  have mU : w (subringIdentity D U) ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    le_max_of_le_right (le_max_left _ _)
  have mBImpl : w (subringIdentity D β) ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    le_max_of_le_right (le_max_right _ _)
  have hMaxIdentity_42 : w (jjImpl D δ (1 / U) β) ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    (maxBound_167 D degreeEqPow hw2Impl hU hβ).trans (max_le prodApply mBImpl)
  have hSizeIdentity_12 : size D w δ U β ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    max_le prodApply (max_le mU mBImpl)
  have hSizeIdentity_11 : size D w δ (1 / U) β ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) :=
    max_le hMaxIdentity_42 (max_le (wi ▸ mU) mBImpl)
  have hSizeEqBy_6 : size D w δ β (1 / U) ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) := by
    refine max_le ?_ (max_le mBImpl (wi ▸ mU))
    rw [unfoldSymbolIdentityEq D δ β (1 / U), Valuation.map_neg]; exact hMaxIdentity_42
  have hSizeBound : size D w δ (1 / U) (1 / U) ≤
      max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) := by
    refine max_le ?_ (max_le (wi ▸ mU) (wi ▸ mU))
    have : jjImpl D δ (1 / U) (1 / U) = 0 := by
      unfold jjImpl; rw [placeMaxPrimrecSucc.symbolEqZero]; simp
    rw [this, map_zero]; exact zero_le
  have hSizeEqBy_5 : size D w δ 1 β ≤ max (w (jjImpl D δ U β)) (max (w (subringIdentity D U)) (w (subringIdentity D β))) := by
    refine max_le ((subringIdentityBound_10 D degreeEqPow hw2Impl β).trans mBImpl) (max_le ?_ mBImpl)
    have : subringIdentity D 1 = 0 := by unfold subringIdentity; rw [Derivation.map_one_eq_zero, zero_div]
    rw [this, map_zero]; exact zero_le
  have e1 := (primeFactorsInProof_7 β (1 / U) (1 / U) hβ hiU hiU).1
  have e2 := (primeFactorsInProof_7 (1 / U) (1 / U) (1 / U) hiU hiU hiU).2.2.1
  have e3Impl := (primeFactorsInProof_7 U β (1 / U) hU hβ hiU).1
  have e4 := (primeFactorsInProof_7 1 β 1 one_ne_zero hβ one_ne_zero).1
  rw [mul_one_div_cancel hU] at e3Impl
  rw [mul_one] at e4
  rw [wi, hSubringIdentityIdentity_17, neg_sq] at e2
  have valuationEqOne_5 : natDegreeIdentity D δ q (1 / U) (β / U) = natDegreeIdentity D δ q (β * (1 / U)) (1 / U) := by
    rw [unfoldEqInProof_25, mul_one_div]
  have toFunInvFun_2 : natDegreeIdentity D δ q β (1 / U) = natDegreeIdentity D δ q (1 / U) β := unfoldEqInProof_25 D δ q _ _
  have e : natDegreeIdentity D δ q (1 / U) (β / U) + natDegreeIdentity D δ q U β - subringIdentity D U ^ 2 =
      (natDegreeIdentity D δ q (β * (1 / U)) (1 / U) - natDegreeIdentity D δ q β (1 / U) - natDegreeIdentity D δ q (1 / U) (1 / U)) +
      (natDegreeIdentity D δ q (1 / U) (1 / U) - subringIdentity D U ^ 2) -
      (natDegreeIdentity D δ q 1 β - natDegreeIdentity D δ q U β - natDegreeIdentity D δ q (1 / U) β) -
      (natDegreeIdentity D δ q 1 β - natDegreeIdentity D δ q 1 β - natDegreeIdentity D δ q 1 β) := by
    rw [valuationEqOne_5, toFunInvFun_2]; ring
  rw [e]
  refine w.map_sub_le (w.map_sub_le (w.map_add_le ?_ ?_) ?_) ?_
  · exact e1.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hSizeEqBy_6 hSizeBound) 2))
  · exact e2.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le mU 2))
  · exact e3Impl.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hSizeIdentity_12 hSizeIdentity_11) 2))
  · exact e4.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hSizeEqBy_5 hSizeEqBy_5) 2))

example {Θ : Γ} (h : Θ ≤ 1) : Θ ^ 7 ≤ Θ ^ 4 := pow_le_pow_right_of_le_one' h (by norm_num)
example {t : Γ} (h : t ≤ 1) : t ^ 7 ≤ 1 := pow_le_one₀ zero_le h

theorem gamLePow_3 (hG : placeMax) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    {w : Valuation F Γ} {δ q : F → F} {L Θ : Γ} (h : PermArithmeticCondition D w δ q u L Θ)
    (hO : One D w δ u L Θ) (hscImpl : smallerPairValuationRatio w u = 1) :
    w (gam D u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7 := by
  obtain ⟨h2, degreeEqPow, frob, -, hnuImpl, hnn, -, hL0Impl, -, hCardLeR, -, -, hOneStrictBound_2⟩ := h
  obtain ⟨hlam, hs, expInProof_149, -⟩ := hO
  have h0 := hu.ne 0; have h1 := hu.ne 1; have h2' := hu.ne 2; have h3 := hu.ne 3
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 memComplSingletonIff
  have hMapDivIdentity_4 : w 2 ≤ 1 := h2.le
  have hSymbol_35 : Θ ≤ 1 := hOneStrictBound_2.le
  have hle := placeMaxPrimrecSucc.leSupMemUnivLe_18 w u
  have hn0Impl : maxCoordinateValuation w u ≠ 0 := ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).2 h0) (hle 0))
  have hminImpl : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) = maxCoordinateValuation w u := by
    unfold smallerPairValuationRatio at hscImpl; rwa [div_eq_one_iff_eq hn0Impl] at hscImpl
  have hMaxEqLeAntisymm : max (w (u 0)) (w (u 1)) = maxCoordinateValuation w u := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have := min_le_left (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [hminImpl] at this
  have hMaxEqLeAntisymm_2 : max (w (u 2)) (w (u 3)) = maxCoordinateValuation w u := by
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    have := min_le_right (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [hminImpl] at this
  have hAddEqLinearCombination_4 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have hAddEqValuation_3 : w (u 2 + u 3) < maxCoordinateValuation w u := by rw [hAddEqLinearCombination_4, Valuation.map_neg]; exact hs
  have hPermIdentity : w (u 0) = w (u 1) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [hMaxEqLeAntisymm] at this; rw [this] at hs; exact lt_irrefl _ hs
  have epsInProof_12 : w (u 2) = w (u 3) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [hMaxEqLeAntisymm_2] at this; rw [this] at hAddEqValuation_3; exact lt_irrefl _ hAddEqValuation_3
  have finsuppStrictBound : w (u 0) = maxCoordinateValuation w u := by rw [← hMaxEqLeAntisymm, hPermIdentity, max_self]
  have w1Impl : w (u 1) = maxCoordinateValuation w u := by rw [← hPermIdentity]; exact finsuppStrictBound
  have hMaxSelfIdentity : w (u 2) = maxCoordinateValuation w u := by rw [← hMaxEqLeAntisymm_2, epsInProof_12, max_self]
  have submoduleExpSym : w (u 3) = maxCoordinateValuation w u := by rw [← epsInProof_12]; exact hMaxSelfIdentity
  have wall : ∀ i, w (u i) = maxCoordinateValuation w u := by
    intro i; fin_cases i
    exacts [finsuppStrictBound, w1Impl, hMaxSelfIdentity, submoduleExpSym]
  have rat : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, wall i, wall j, div_self hn0Impl]
  have hc : w (u 0 + u 1) < w (u 1) := by rw [w1Impl]; exact hs
  have hLtIrreflStrictBound : sumIdentityUnfoldEq w u = u := by unfold sumIdentityUnfoldEq; simp [hPermIdentity, epsInProof_12]
  rw [hLtIrreflStrictBound] at hlam expInProof_149
  obtain ⟨-, c2, c3Impl, -, ofNatCond_2⟩ := expInProof_149 submoduleExpSym
  rw [if_pos hc, rat 1 3, mul_one] at ofNatCond_2
  rw [rat 1 3, one_pow, div_one, map_mul, rat 0 1, one_mul, map_pow] at c3Impl
  have hmxImpl : max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ≤ Θ ^ 4 :=
    max_le (mul_le_of_le_one_left' (pow_le_one₀ zero_le hMapDivIdentity_4))
      (pow_le_pow_right_of_le_one' hSymbol_35 (by norm_num))
  have hPowEqPowLeOne_10 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hSymbol_35
  have hPowIdentity_818 : w ((u 0 + u 1) / u 3) ^ 7 ≤ Θ ^ 4 := c2.trans hmxImpl
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have filterInProof_54 : ((u 0 + u 1) / u 3) ≠ 0 := div_ne_zero hs0 h3
  have hU0Impl : (-u 1 / u 3) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hl : subringIdentity D (-u 1 / u 3) = lam D u := by
    rw [neg_div, subringIdentityIdentity_78]; rfl
  have wl : w (subringIdentity D (-u 1 / u 3)) = L := by rw [hl, hlam]
  have hLamNonneg_2 : lam D u ≠ 0 := fun e => hL0Impl (by rw [← hlam, e, map_zero])
  have hTMembership_2 : w (subringIdentity D (u 0 / u 1)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e : subringIdentity D (u 0 / u 1) = tA D u * lam D u := by
      unfold tA; exact (div_mul_cancel₀ _ hLamNonneg_2).symm
    rw [e, map_mul, hlam, mul_pow]
    exact mul_le_mul' (c3Impl.trans hmxImpl) le_rfl
  have hSubringIdentityEqBy_20 : w (((u 0 + u 1) / u 3) * subringIdentity D ((u 0 + u 1) / u 3)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e := subringIdentityIdentity_192 D hu.ne hs0
    have e' : ((u 0 + u 1) / u 3) * subringIdentity D ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3) * subringIdentity D (-u 1 / u
        3) + u 1 / u 3 * (u 0 / u 1 * subringIdentity D (u 0 / u 1)) := by
      rw [← e]; ring
    rw [e']
    refine powLeM_3 ?_ ?_
    · rw [map_mul, wl, mul_pow]; exact mul_le_mul' hPowIdentity_818 le_rfl
    · rw [map_mul, map_mul, rat 1 3, rat 0 1, one_mul, one_mul]; exact hTMembership_2
  have hPowBound_158 : (w ((u 0 + u 1) / u 3) * w (jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L
      ^ 14 := by
    have hMulIdentity_353 : u 1 * nonnegativeMaxNonnegative D δ u = ((u 0 + u 1) / u 3) * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      unfold nonnegativeMaxNonnegative; field_simp
    rw [hMulIdentity_353, map_div₀, hlam, div_pow] at ofNatCond_2
    have hPowIdentity_463 : w (((u 0 + u 1) / u 3) * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 = Θ * L ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 hL0Impl)).1 ofNatCond_2
    have maxMinorValuationRatio := subLeSubringIdentity_9 D degreeEqPow hw2Impl (div_ne_zero h1 h3) filterInProof_54
    rw [← neg_div] at maxMinorValuationRatio
    have hle2 : w ((u 0 + u 1) / u 3) * w (jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
        max (w (((u 0 + u 1) / u 3) * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 + u 1) / u
            3) * subringIdentity D ((u 0 + u 1) / u 3))) := by
      rw [← map_mul]
      have e : ((u 0 + u 1) / u 3) * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3)
          * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3) +
          ((u 0 + u 1) / u 3) * (jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) - jjImpl D δ (u 1 / u 3) ((u 0
              + u 1) / u 3)) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul, map_mul]; exact mul_le_mul' le_rfl maxMinorValuationRatio
    refine (pow_le_pow_left₀ zero_le hle2 14).trans ?_
    rcases le_total (w (((u 0 + u 1) / u 3) * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 +
        u 1) / u 3) * subringIdentity D ((u 0 + u 1) / u 3))) with hh | hh
    · rw [max_eq_right hh]; exact powBoundInProof_1436 hSymbol_35 hSubringIdentityEqBy_20
    · rw [max_eq_left hh]; exact powBoundInProof_979 hSymbol_35 hPowIdentity_463
  have hSubringIdentityIdentity_50 : (w ((u 0 + u 1) / u 3) * w (subringIdentity D (-u 1 / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    powBoundInProof_1436 hSymbol_35 (by rw [wl, mul_pow]; exact mul_le_mul' hPowIdentity_818 le_rfl)
  have hSubringIdentityIdentity_20 : (w ((u 0 + u 1) / u 3) * w (subringIdentity D ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    powBoundInProof_1436 hSymbol_35 (by rw [← map_mul]; exact hSubringIdentityEqBy_20)
  have hM : (w ((u 0 + u 1) / u 3) * max (w (jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w (subringIdentity
      D (-u 1 / u 3))) (w (subringIdentity D ((u 0 + u 1) / u 3))))) ^ 14 ≤
      Θ ^ 4 * L ^ 14 := maxLeK hPowBound_158 (maxLeK hSubringIdentityIdentity_50 hSubringIdentityIdentity_20)

  have hK : w 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [hCardLeR]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have hSymbol_5 : CondSuccCondition D w u := ⟨hnn, hc, by rw [submoduleExpSym, ← w1Impl]; exact hc⟩
  have hac := placeMaxPrimrecSucc.swapIdentity_23 u
  have hByIdentity_137 : CondSuccCondition D w (existsFrameFlat u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [placeMaxPrimrecSucc.arithmeticIdentity_9, hac, placeMaxPrimrecSucc.arithmeticIdentity_60]
      exact hnn
    · show w (u 2 + u 3) < w (u 3)
      rw [submoduleExpSym]; exact hAddEqValuation_3
    · show w (u 2 + u 3) < w (u 1)
      rw [w1Impl]; exact hAddEqValuation_3
  have inlInr_2 : w (gam_3 D δ q u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hnuImpl 1 (gam_3 D δ q u / u 0)
    simp only [Equiv.Perm.coe_one, Function.comp_id] at n
    have n' := n (Or.inl ⟨hSymbol_5, rfl⟩)
    rw [hK] at n'
    unfold isUnitIffEval at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have mvPolynomialInProof_12 : (∏ i, u i) ^ 2 * (gam_3 D δ q u / u 0) ^ 7 / u 0 =
        gam_3 D δ q u ^ 7 * ((u 1 / u 0) ^ 2 * (u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    rw [mvPolynomialInProof_12] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have N2 : w (gam_3 D δ q (existsFrameFlat u)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := hnuImpl (swap 0 2 * swap 1 3) (gam_3 D δ q (existsFrameFlat u) / existsFrameFlat u 0)
    rw [← hac] at n
    have n' := n (Or.inl ⟨hByIdentity_137, rfl⟩)
    rw [hK] at n'
    unfold isUnitIffEval at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have mvPolynomialInProof_12 : (∏ i, existsFrameFlat u i) ^ 2 * (gam_3 D δ q (existsFrameFlat u) / existsFrameFlat u 0) ^ 7 / existsFrameFlat u 0 =
        gam_3 D δ q (existsFrameFlat u) ^ 7 * ((u 3 / u 2) ^ 2 * (u 0 / u 2) ^ 2 * (u 1 / u 2) ^ 2) := by
      rw [Fin.prod_univ_four]
      show (u 2 * u 3 * u 0 * u 1) ^ 2 * (gam_3 D δ q (existsFrameFlat u) / u 2) ^ 7 / u 2 = _
      field_simp
    rw [mvPolynomialInProof_12] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have hMulBoundIdentity_10 : 1 + ((u 0 + u 1) / u 3) = -u 2 / u 3 := by
    field_simp; linear_combination hAddEqLinearCombination_4
  have h1b : 1 + ((u 0 + u 1) / u 3) ≠ 0 := by rw [hMulBoundIdentity_10]; exact div_ne_zero (neg_ne_zero.2 h2') h3
  have hAddEqNegDiv : w (1 + ((u 0 + u 1) / u 3)) = 1 := by rw [hMulBoundIdentity_10, neg_div, Valuation.map_neg, rat]
  have hAddIdentity_341 : ((u 0 + u 1) / u 3) + (-u 1 / u 3) = u 0 / u 3 := by ring
  have hAddEqRat : w (((u 0 + u 1) / u 3) + (-u 1 / u 3)) = 1 := by rw [hAddIdentity_341, rat]
  have submoduleInProof_166 : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, rat]
  have hX := gamEqSubringIdentity_2 D δ q u h1b
  have hY := gamEqSubringIdentity_2 D δ q (existsFrameFlat u)
    (show 1 + (u 2 + u 3) / u 1 ≠ 0 by
      rw [show 1 + (u 2 + u 3) / u 1 = -u 0 / u 1 by
        field_simp; linear_combination hu.eq.symm.trans (Fin.sum_univ_four u) |>.symm]
      exact div_ne_zero (neg_ne_zero.2 h0) h1)

  simp only [show existsFrameFlat u 0 = u 2 from rfl, show existsFrameFlat u 1 = u 3 from rfl,
    show existsFrameFlat u 3 = u 1 from rfl] at hY
  have hFieldSimpIdentity_2 : -u 3 / u 1 = 1 / (-u 1 / u 3) := by field_simp
  have hLamIdentityIdentity_2 : (u 2 + u 3) / u 1 = ((u 0 + u 1) / u 3) / (-u 1 / u 3) := by
    rw [hAddEqLinearCombination_4]; field_simp
  have hSubringIdentityIdentity_17 : subringIdentity D (1 / (-u 1 / u 3)) = -subringIdentity D (-u 1 / u 3) := by
    rw [one_div]; exact placeMaxPrimrecSucc.subringIdentityIdentity_165 D hU0Impl
  have hSubringIdentityIdentity_37 : subringIdentity D (((u 0 + u 1) / u 3) / (-u 1 / u 3)) = subringIdentity D ((u 0 + u 1) / u 3) - subringIdentity D (-u 1 / u
      3) :=
    placeMaxPrimrecSucc.subringIdentityIdentity_154 D filterInProof_54 hU0Impl
  rw [hFieldSimpIdentity_2, hLamIdentityIdentity_2, hSubringIdentityIdentity_17, hSubringIdentityIdentity_37] at hY
  have hSupportEqBy_5 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hg := gamEqSubringIdentity_3 D hu.ne hSupportEqBy_5 hs0
  have hmainImpl := addEqSubmoduleZMod hU0Impl hg hX hY
  have b1Impl : w (gam_3 D δ q u * (1 + ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 :=
      by
    rw [map_mul, map_pow, hAddEqNegDiv, one_pow, mul_one]; exact inlInr_2
  have b2Impl : w ((-u 1 / u 3) ^ 2 * (gam_3 D δ q (existsFrameFlat u) * (1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3))
      ^ 2)) ^ 7 ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have e : 1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3) = -u 0 / u 1 := by
      field_simp; ring
    rw [map_mul, map_pow, submoduleInProof_166, one_pow, one_mul, map_mul, map_pow, e, neg_div, Valuation.map_neg,
      rat, one_pow, mul_one]
    exact N2
  have f1 := sizeBound_27 D frob hU0Impl filterInProof_54
  have b3Impl : w (2 * (((u 0 + u 1) / u 3) ^ 2 * natDegreeIdentity D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 7 ≤ w
      2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (powBoundInProof_1935 hM)
    rw [map_mul, map_mul, map_pow, mul_pow]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl f1)
  have hE := subringIdentityLeMax_14 hG hu h2 degreeEqPow frob hU0Impl filterInProof_54
  have b4Impl : w (((u 0 + u 1) / u 3) ^ 2 * (natDegreeIdentity D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u
      1 / u 3)) + natDegreeIdentity D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) -
      subringIdentity D (-u 1 / u 3) ^ 2)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (powBoundInProof_1935 hM)
    rw [map_mul, map_pow, mul_pow]
    calc w ((u 0 + u 1) / u 3) ^ 2 * w (natDegreeIdentity D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u 1
        / u 3)) + natDegreeIdentity D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - subringIdentity D (-u 1 / u 3) ^ 2)
        ≤ w ((u 0 + u 1) / u 3) ^ 2 * (w 2 * max (w (jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max
            (w (subringIdentity D (-u 1 / u 3))) (w (subringIdentity D ((u 0 + u 1) / u 3)))) ^ 2) :=
          mul_le_mul' le_rfl hE
      _ = _ := by ac_rfl
  have pointSubmoduleLePow : w (2 * (((u 0 + u 1) / u 3) * subringIdentity D (-u 1 / u 3) * (((u 0 + u 1) / u 3) * subringIdentity D ((u 0 + u
      1) / u 3)))) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    rw [map_mul, map_mul, map_mul, wl]
    exact powBoundInProof_1940 hPowIdentity_818 hSubringIdentityEqBy_20 hSymbol_35
  have hSummableNormMulPowIdentity := powLeM_3 (powLeM_3 (powLeM_9 (powLeM_9 b1Impl b2Impl)
    b3Impl) b4Impl) pointSubmoduleLePow
  rw [← hmainImpl] at hSummableNormMulPowIdentity
  simp only [map_mul, wl, hAddEqRat, hAddEqNegDiv, mul_one, mul_pow] at hSummableNormMulPowIdentity
  have e : w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 = w 2 ^ 7 * Θ ^ 4 * L ^ 7 * L ^ 7 := by
    rw [← pow_mul, mul_assoc (w 2 ^ 7 * Θ ^ 4), ← pow_add]
  rw [e, mul_comm (L ^ 7)] at hSummableNormMulPowIdentity
  exact le_of_mul_le_mul_right hSummableNormMulPowIdentity (pow_pos (zero_lt_iff.2 hL0Impl) 7)

theorem arithmeticGt_14 : placeMax → PrimCondition → SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, Arithmetic.LevelSeven.pairedWronskianRatio D (C.S y).finsuppStrictBound u < Arithmetic.LevelSeven.maxWronskianRatio D (C.S y).finsuppStrictBound u ∧
      ∀ d, Arithmetic.LevelSeven.pairedWronskianRatio D ((C.S y).w d) u < Arithmetic.LevelSeven.maxWronskianRatio D ((C.S y).w d) u) →
    ∀ L Θ, (∀ y, (C.S y).finsuppStrictBound (lam D (sumIdentityUnfoldEq (C.S y).finsuppStrictBound u)) = L ∧
      ∀ d, (C.S y).w d (lam D (sumIdentityUnfoldEq ((C.S y).w d) u)) = L) →
    (∀ y, Arithmetic.LevelSeven.dEqAdd D (C.S y).finsuppStrictBound (C.S y).δ0 u = Θ ^ 28 * L ^ 98) →
    (∀ y, Arithmetic.FourTermFunctionFields.PrimrecSuccOneCondition u (C.S y) L Θ) →
    ∀ y, Arithmetic.FourTermFunctionFields.IsNeronIsProperCondition u (C.S y) L Θ := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hz L Θ basisInProof_18 hCardLeR hN y hscImpl
  obtain ⟨q0, hq0Impl⟩ := (placeMaxPrimrecSucc.permLeArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y).1
  have htargetInProof := (placeMaxPrimrecSucc.permLeArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y).2 q0 hq0Impl
  have hsmImpl : (C.S y).finsuppStrictBound 2 < 1 := by simpa using (C.S y).small
  obtain ⟨hL, hIcoMembership_2, hΘ, hPrimrecSuccEqZero_11, hOneStrictBound_2, hO, -⟩ := hN y
  exact gamLePow_3 hG arithmeticLevelSeven_35 ⟨hsmImpl, (C.S y).subgroupEquivIdentity, hq0Impl, htargetInProof.1, htargetInProof.2, (hz y).1, (basisInProof_18 y).1, hL, hIcoMembership_2,
    hCardLeR y, hΘ, hPrimrecSuccEqZero_11, hOneStrictBound_2⟩ hO hscImpl

end TwoAdicUniformBounds

theorem valCondition_17 : ValCondition_4 := by
  intro hG hQ K F _ _ _ _ _ D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C x hx
  have hz := TwoAdicUniformBounds.arithmeticStrictBound_21 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C x hx
  obtain ⟨L, hL, hIcoMembership_2, basisInProof_18⟩ := TwoAdicUniformBounds.lNePrimrecSucc hG hQ arithmeticLevelSeven_35 isIntegralInProof_181 hB C hz
  obtain ⟨Θ, hΘ, hPrimrecSuccEqZero_11, hOneStrictBound_2, hCardLeR⟩ :=
    TwoAdicUniformBounds.lamNePrimrecSucc_2 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hz L hL hIcoMembership_2 basisInProof_18
  have hN : ∀ y, Arithmetic.FourTermFunctionFields.PrimrecSuccOneCondition u (C.S y) L Θ := by
    intro y
    obtain ⟨q0, hq0Impl⟩ := (TwoAdicUniformBounds.placeMaxPrimrecSucc.permLeArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y).1
    have htargetInProof := (TwoAdicUniformBounds.placeMaxPrimrecSucc.permLeArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y).2 q0 hq0Impl
    have hsmImpl : (C.S y).finsuppStrictBound 2 < 1 := by simpa using (C.S y).small
    refine ⟨hL, hIcoMembership_2, hΘ, hPrimrecSuccEqZero_11, hOneStrictBound_2, ?_, fun e => ?_⟩
    · exact TwoAdicUniformBounds.oneInProof_4 hG arithmeticLevelSeven_35
        ⟨hsmImpl, (C.S y).subgroupEquivIdentity, hq0Impl, htargetInProof.1, htargetInProof.2, (hz y).1, (basisInProof_18 y).1, hL, hIcoMembership_2, hCardLeR y, hΘ, hPrimrecSuccEqZero_11, hOneStrictBound_2⟩
    · have htwo := TwoAdicUniformBounds.placeMaxPrimrecSucc.constMapOfNatEq_2 (C.S y) e
      have hBC := TwoAdicUniformBounds.placeMaxPrimrecSucc.permGt_2 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y e
      have hBA := (TwoAdicUniformBounds.placeMaxPrimrecSucc.dirEqArithmetic hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C y e).1
      have hsme : (C.S y).w e 2 < 1 := by rw [htwo]; exact hsmImpl
      exact TwoAdicUniformBounds.oneInProof_4 hG arithmeticLevelSeven_35
        ⟨hsme, (C.S y).ap e, C.frob y e, hBC.1, hBC.2, (hz y).2 e, (basisInProof_18 y).2 e, hL, hIcoMembership_2,
          hBA.trans (hCardLeR y), hΘ, hPrimrecSuccEqZero_11, hOneStrictBound_2⟩
  exact ⟨L, Θ, fun y => ⟨hN y,
    TwoAdicUniformBounds.arithmeticGt_14 hG hQ K F D u arithmeticLevelSeven_35 isIntegralInProof_181 B hB C hz L Θ basisInProof_18 hCardLeR hN y⟩⟩

end Arithmetic.FourTermFunctionFields
