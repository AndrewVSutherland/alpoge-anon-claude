module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.ArithmeticVariants.SharpInequalityAssembly.ProdBound
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open AbcStatement NumberField MvPolynomial Arithmetic.V.PairForm Arithmetic.V.PairForm.PosMatrixSubData Arithmetic.V.EffectiveForm.Field
open Arithmetic.WittVectorMethod.NumberFieldSide (supportCoeff supportCoeffBound_3 supportCoeffIdentity supportCoeffLeNatAbs supportCoeffBound supportCoeffBound_5
  supportCoeffBound_2 supportCoeffBound_7 supportCoeffEqOne)

section CoeffCondition
variable {G : ℕ → ℕ}

private theorem mulLePow_3 (hG : ValuationCondition G) (b : ℕ) : 4 * b + 4 ≤ G b ∧ 2 ^ b ≤ G b ∧ 3 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ b ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h4 : 4 * b + 4 ≤ G b := le_trans (by nlinarith) (h2.trans (hG.2 b))
  exact ⟨h4, h3.trans (hG.2 b), by omega⟩

private theorem idLeG_2 (hG : ValuationCondition G) : id ≤ G := fun b => by
  have := (mulLePow_3 hG b).1
  simp only [id]
  omega

private theorem powBoundInProof_6 (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (idLeG_2 hG) hij b

private theorem powBoundInProof_120 (hG : ValuationCondition G) {b : ℕ} (hb : 1 ≤ b) : 100 * G b ^ 5 ≤ G (G b) := by
  set a := G b
  have ha : 27 ≤ a := le_trans (by norm_num)
    ((Nat.pow_le_pow_left (show 3 ≤ b + 2 by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (show 3 ≤ b + 2 by omega)).trans (hG.2 b)))
  have h7 : (a + 2) ^ 7 ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : a ^ 5 ≤ (a + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 100 ≤ (a + 2) ^ 2 := by nlinarith
  calc 100 * a ^ 5 ≤ (a + 2) ^ 2 * (a + 2) ^ 5 := Nat.mul_le_mul h2 h5
    _ = (a + 2) ^ 7 := by ring
    _ ≤ G a := h7.trans (hG.2 a)

end CoeffCondition

section PairFilterLogUpdateCommData

private theorem boundedDegree {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded g p)
    (hgh : g ≤ h) : Bounded h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : AlgOfSize g y x) (hgh : g ≤ h) : AlgOfSize h y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, boundedDegree hb hgh, he⟩

private theorem algOfSize_9 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {x : K}
    {c : ℤ} (hc : c.natAbs ≤ 1) (hx : x = c) : AlgOfSize 1 y x := by
  refine ⟨X none - C c, fun h => ?_, ⟨?_, ?_⟩, by simp [hx]⟩
  · have := congrArg totalDegree (sub_eq_zero.1 h)
    rw [totalDegree_X, totalDegree_C] at this
    exact one_ne_zero this
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_X _).le
    · rw [totalDegree_C]; exact Nat.zero_le _
  · change supportCoeff (X none - C c) ≤ 2 ^ 1
    rw [sub_eq_add_neg]
    refine (supportCoeffBound_3 _ _).trans ?_
    rw [supportCoeffIdentity, X, C_apply, supportCoeffLeNatAbs, supportCoeffLeNatAbs]
    simp only [Int.natAbs_one]
    omega

private theorem supportCoeffBound_9 {σ τ : Type} (e : σ → τ) (p : MvPolynomial σ ℤ) :
    supportCoeff (rename e p) ≤ supportCoeff p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (supportCoeffBound _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, supportCoeffLeNatAbs]

private theorem boundedDegreeRename {σ τ : Type} (e : σ → τ) {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded g p) : Bounded g (rename e p) :=
  ⟨(totalDegree_rename_le e p).trans hp.1, (supportCoeffBound_9 e p).trans hp.2⟩

private theorem aevalLeSupport_3 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1) (p : MvPolynomial σ ℤ) :
    w (aeval ξ p) ≤ supportCoeff p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w.1.sum_le _ _).trans ?_
  rw [supportCoeff, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  change w (aeval ξ (monomial s (p.coeff s))) ≤ _
  rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, infinitePlaceNormEmbeddingEqEq,
    Nat.cast_natAbs, Int.cast_abs]
  have hprodImpl : w (s.prod fun i k => ξ i ^ k) ≤ 1 := by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ i)
  exact (mul_le_mul_of_nonneg_left hprodImpl (abs_nonneg _)).trans (mul_one _).le

end PairFilterLogUpdateCommData

section Laws
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private def indepInProof_9 (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) : FieldCharZeroCharZeroQuotData where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := hT

private theorem algOfSize_7 (hL : SizeCalculus.ModelCondition G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a : P.K} (ha : AlgOfSize h (P.x ∘ T) a) : AlgOfSize (G h) (P.x ∘ T) a⁻¹ :=
  (hL.1 (indepInProof_9 P T hT) h a a ha ha).2.2.2.1

private theorem algOfSize_26 (hL : SizeCalculus.ModelCondition G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a b : P.K} (ha : AlgOfSize h (P.x ∘ T) a) (hb : AlgOfSize h (P.x ∘ T) b) :
    AlgOfSize (G h) (P.x ∘ T) (a * b) :=
  (hL.1 (indepInProof_9 P T hT) h a b ha hb).2.1

private theorem algOfSize_34 (hL : SizeCalculus.ModelCondition G) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    {h : ℕ} {ι : Type} {w : ι → P.K} {x : P.K} (hw : ∀ l, AlgOfSize h (P.x ∘ T) (w l))
    (hx : QuotOfSize h w x) : AlgOfSize (G h) (P.x ∘ T) x :=
  (hL.2.1 (indepInProof_9 P T hT) h ι).1 w x hw hx

private theorem dimBound {g : ℕ} (hP : AlgebraicIndependentAlgOfSize g P T) : P.n ≤ g + 1 := by
  have h := Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem algOfSizeMatrixDet (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {g : ℕ}
    (hP : AlgebraicIndependentAlgOfSize g P T) (hD : ArithmeticEffectiveFormCondition P T) (v : Fin P.n → P.K)
    (hvImpl : ∀ i, AlgOfSize (G g) (P.x ∘ T) (v i)) :
    AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDet v) := by
  have hn : P.n ≤ G g := (dimBound hP).trans (by have := (mulLePow_3 hG g).1; omega)
  have hderImpl : ∀ i j, AlgOfSize (G (G g)) (P.x ∘ T) (P.aevalEqPolynomial j (v i)) := fun i j => by
    refine hL.2.2.2.2.2.2.2.1 (indepInProof_9 P T hP.2.1) (G g) (P.aevalEqPolynomial j) (v i)
      ⟨(Fintype.card_fin P.n).trans_le hn, (Fintype.card_fin P.n).trans_le hn, fun l => ?_⟩ (hvImpl i)
    refine algOfSize (algOfSize_9 _ (c := if (show Fin P.n from l) = j then 1 else 0)
      (by split_ifs <;> simp) ?_) (by have := (mulLePow_3 hG g).2.2; omega)
    change P.aevalEqPolynomial j (P.x (T l)) = _
    rw [hD l j]
    split_ifs <;> simp <;> rfl
  have hNormLeX : ∀ i j, AlgOfSize (G (G (G g))) (P.x ∘ T)
      (Matrix.of (fun i j => P.aevalEqPolynomial j (v i) / v i) i j) := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact algOfSize_26 hL hP.2.1 (hderImpl i j) (algOfSize_7 hL hP.2.1 (hvImpl i))
  exact (hL.2.1 (indepInProof_9 P T hP.2.1) (G (G (G g))) (Fin P.n)).2 _
    (by simpa using hn.trans (powBoundInProof_6 hG (show 1 ≤ 3 by norm_num) g)) hNormLeX

private theorem algOfSize_95 (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {g : ℕ}
    (hP : AlgebraicIndependentAlgOfSize g P T) (hD : ArithmeticEffectiveFormCondition P T) {m k N : ℕ} {f : Fin N → P.K}
    (C : PairForm.UniformlyEncardCondition P m k f) (hC : DenBoundedDegreeCondition g C) (i : Fin N) :
    AlgOfSize (G^[5] g) (P.x ∘ T) (f i) := by
  classical
  have hT := hP.2.1
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.chartImpl t = 0),
      specIdentity_3 P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : specIdentity_3 P (C.chartImpl t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold specIdentity_3 at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have subgroupInProof_13 : G g ≤ G^[4] g := powBoundInProof_6 hG (show 1 ≤ 4 by norm_num) g
  have hPowBound_78 : g ≤ G^[4] g := (idLeG_2 hG g).trans subgroupInProof_13
  have hAckIdentity_2 : 4 * g ≤ G^[4] g := (by have := (mulLePow_3 hG g).1; omega : 4 * g ≤ G g).trans subgroupInProof_13
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.algebraMapIff × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.chartImpl t)) fun j => P.x j / P.x (C.chartImpl t))
      fun q => P.matrixDet (C.u t q.1 q.2)
  have hW : ∀ l, AlgOfSize (G^[4] g) (P.x ∘ T) (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact algOfSize (hP.2.2.1 (C.chartImpl t)) hPowBound_78
    · change AlgOfSize _ _ (P.x j / P.x (C.chartImpl t))
      rw [div_eq_mul_inv]
      exact algOfSize (algOfSize_26 hL hT (algOfSize (hP.2.2.1 j) (idLeG_2 hG g))
        (algOfSize_7 hL hT (hP.2.2.1 (C.chartImpl t))))
        (powBoundInProof_6 hG (show 2 ≤ 4 by norm_num) g)
    · exact algOfSizeMatrixDet hG hL hP hD _ fun i =>
        algOfSize_34 hL hT hP.2.2.1 (hC.2.2.2 t a l i)
  have hX : ∀ q,
      supportCoeff (X q : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.algebraMapIff × Fin m)) ℤ) = 1 :=
    fun q => by rw [X, supportCoeffLeNatAbs, Int.natAbs_one]
  have hdegImpl : (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.algebraMapIff × Fin m)) ℤ)
        ).totalDegree ≤ k + (g + m) := by
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
      refine (totalDegree_mul _ _).trans (add_le_add
        ((totalDegree_rename_le _ _).trans (hC.2.2.1 t i a).1) ?_)
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [totalDegree_X]
  have hl1Impl : supportCoeff (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.algebraMapIff × Fin m)) ℤ))
        ≤ C.algebraMapIff * 2 ^ g := by
    refine (supportCoeffBound_2 _ _).trans ?_
    refine (Nat.mul_le_mul ((supportCoeffBound_7 _ _).trans (by rw [hX, one_pow]))
      ((supportCoeffBound _ _).trans (Finset.sum_le_sum (g := fun _ => 2 ^ g) fun a _ => ?_))).trans
      (by simp)
    refine (supportCoeffBound_2 _ _).trans ?_
    refine (Nat.mul_le_mul ((supportCoeffBound_9 _ _).trans (hC.2.2.1 t i a).2)
      ((supportCoeffBound_5 _ _).trans (Finset.prod_le_one fun l _ => (hX _).le))).trans (mul_one _).le
  have hRangeEqBy_2 : C.algebraMapIff ≤ 2 ^ g :=
    (show C.algebraMapIff ≤ g by have := hC.1; omega).trans Nat.lt_two_pow_self.le
  refine Function.iterate_succ_apply' G 4 g ▸ algOfSize_34 hL hT hW ⟨_, _,
    boundedDegree (⟨hdegImpl.trans (by have := hC.1; omega), hl1Impl.trans ?_⟩ : Bounded (4 * g) _) hAckIdentity_2,
    boundedDegree (boundedDegreeRename (Sum.inl ∘ some) (hC.2.1 t).1) hPowBound_78, ?_, ?_⟩
  · calc C.algebraMapIff * 2 ^ g ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ hRangeEqBy_2
      _ = 2 ^ (2 * g) := by ring
      _ ≤ 2 ^ (4 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rwa [aeval_rename]
  · have he := C.expand t i
    unfold specIdentity_3 at he
    simp only [map_mul, map_pow, map_sum, map_prod, aeval_X, aeval_rename]
    change aeval (fun j => P.x j / P.x (C.chartImpl t)) (C.s t) * f i =
      P.x (C.chartImpl t) ^ k * ∑ a, aeval (fun j => P.x j / P.x (C.chartImpl t)) (C.c t i a) *
        ∏ l, P.matrixDet (C.u t a l)
    rw [← he]
    have := pow_ne_zero k (P.x_ne (C.chartImpl t))
    field_simp

end Laws

theorem algOfSizePowBound : LiftDualConditionCondition_3 := by
  classical
  intro G G' liftInProof_39 hL g P T m k N f C hf hP hD hC
  have hG := liftInProof_39.1
  have hT := hP.2.1
  have hlev : ∀ {i x}, i ≤ 99 → AlgOfSize (G^[i] g) (P.x ∘ T) x → AlgOfSize (G' g) (P.x ∘ T) x :=
    fun hi hx => algOfSize hx ((powBoundInProof_6 hG hi g).trans (liftInProof_39.2 g))
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, hMulLeAdd⟩ := P.proper
  have hu : ∀ t a l i, AlgOfSize (G g) (P.x ∘ T) (C.u t a l i) :=
    fun t a l i => algOfSize_34 hL hT hP.2.2.1 (hC.2.2.2 t a l i)
  have hJImpl : ∀ t a l, AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDet (C.u t a l)) :=
    fun t a l => algOfSizeMatrixDet hG hL hP hD _ (hu t a l)
  set a := G g with ha
  have hga : 4 * g + 4 ≤ a := (mulLePow_3 hG g).1
  have h2aImpl : 2 ^ g ≤ a := (mulLePow_3 hG g).2.1
  have ha1Impl : 1 ≤ a := by omega
  have hcb := hC.1
  have hpb := hP.1
  have hna : P.n ≤ a := (dimBound hP).trans (by omega)
  have hgg : 100 * a ^ 5 ≤ G' g :=
    (powBoundInProof_120 hG (by have := C.den_pos; omega)).trans
      ((powBoundInProof_6 hG (show 2 ≤ 99 by norm_num) g).trans (liftInProof_39.2 g))
  have depInProof_131 : a ≤ a ^ 5 := le_self_pow₀ ha1Impl (by norm_num)
  have dualCondition_5 : a ^ 3 ≤ a ^ 5 := Nat.pow_le_pow_right ha1Impl (by norm_num)
  have hPowEqPowLePowRight_2 : a ^ 4 ≤ a ^ 5 := Nat.pow_le_pow_right ha1Impl (by norm_num)
  let e := (Fintype.equivFin
    {q : Fin C.measurableSetLeVolume × Fin C.algebraMapIff × Fin m // P.matrixDet (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.measurableSetLeVolume × Fin C.algebraMapIff × Fin m) ⊕ (Fin C.measurableSetLeVolume × Fin C.algebraMapIff × Fin m)) ⊕
      ((Fin C.measurableSetLeVolume × Fin C.algebraMapIff × Fin m × Fin P.n) ⊕
        (Fin C.measurableSetLeVolume × Fin C.algebraMapIff × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.matrixDet (C.u q.1 q.2.1 q.2.2))
            fun q => (P.matrixDet (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2)
            fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.measurableSetLeVolume * C.algebraMapIff * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, Finset.univ.image gen, ?_, ⟨?_, ?_⟩,
    fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    have hn : Fintype.card {q : Fin C.measurableSetLeVolume × Fin C.algebraMapIff × Fin m //
        P.matrixDet (C.u q.1 q.2.1 q.2.2) ≠ 0} ≤ a * (a * a) := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp only [Fintype.card_prod, Fintype.card_fin]
      gcongr <;> omega
    have hR : C.den * (C.measurableSetLeVolume * C.algebraMapIff * 2 ^ g * 2 ^ g + 1) ≤ a * (a * a * a * a + 1) := by
      gcongr <;> omega
    have : a * (a * a) = a ^ 3 := by ring
    have : a * (a * a * a * a + 1) = a ^ 5 + a := by ring
    linarith
  ·
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc _ ≤ (a + a) + ((a + 2) + ((a * (a * a) + a * (a * a)) +
          (a * (a * (a * a)) + a * (a * (a * a))))) := by gcongr <;> omega
      _ ≤ 100 * a ^ 5 := by
        have : a * (a * a) = a ^ 3 := by ring
        have : a * (a * (a * a)) = a ^ 4 := by ring
        nlinarith
      _ ≤ G' g := hgg
  ·
    intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rcases q with ((b | b) | ((i | (_ | _)) | ((q | q) | (q | q))))
    · exact hlev (i := 0) (by norm_num) (hP.2.2.1 b)
    · exact hlev (i := 1) (by norm_num) (algOfSize_7 hL hT (hP.2.2.1 b))
    · exact hlev (by norm_num) (algOfSize_95 hG hL hP hD C hC i)
    · refine hlev (i := 2) (by norm_num) (algOfSize_7 hL hT (algOfSize_34 hL hT hP.2.2.1
        ⟨P.g j₀, 1, hP.2.2.2 j₀, ⟨by simp, ?_⟩, by simp, by simp⟩))
      change supportCoeff (1 : MvPolynomial (Fin (P.M + 1)) ℤ) ≤ 2 ^ g
      rw [supportCoeffEqOne]
      exact Nat.one_le_two_pow
    · exact hlev (i := 6) (by norm_num)
        (algOfSize_7 hL hT (algOfSize_95 hG hL hP hD C hC i₀))
    · exact hlev (by norm_num) (hJImpl _ _ _)
    · exact hlev (i := 5) (by norm_num) (algOfSize_7 hL hT (hJImpl _ _ _))
    · exact hlev (i := 1) (by norm_num) (hu _ _ _ _)
    · exact hlev (i := 2) (by norm_num) (algOfSize_7 hL hT (hu _ _ _ _))
  ·
    intro F _ _ z denPos
    have mem : ∀ q, gen q ∈ z.A := fun q => denPos _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
    have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
    have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
    have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
    have hJLeIsLocalRing : ∀ t a l, P.matrixDet (C.u t a l) ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
    have hJi : ∀ t a l, (P.matrixDet (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
    have hum : ∀ t a l i, C.u t a l i ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
    have hy : z.val (f i₀) ≠ 0 := (eqOrNeInvZeroEq z (hf i₀) hfi hi₀).2
    choose tFImpl relIntermediateField constantHImpl hbF huF using fun w : FinitePlace F =>
      existsExistsMaxImageUniv P C z hx hxi hf hJLeIsLocalRing hum hui hy
        (R := C.den * (C.measurableSetLeVolume * C.algebraMapIff * 2 ^ g * 2 ^ g + 1)) (Dvd.intro _ rfl) w
    choose addBoundGt aI hgIImpl hbIImpl using fun w : InfinitePlace F =>
      prodBound_3 P C z hx hxi hf hJLeIsLocalRing hy
        (R := C.den * (C.measurableSetLeVolume * C.algebraMapIff * 2 ^ g * 2 ^ g + 1))
        (Lr := 2 ^ g) (IsOpenIsConnectedCondition := 2 ^ g) w
        (fun t ξ hξ => (aevalLeSupport_3 w ξ hξ _).trans (Nat.cast_le.2 (hC.2.1 t).2.2))
        (fun t i a ξ hξ =>
          (aevalLeSupport_3 w ξ hξ _).trans (Nat.cast_le.2 (hC.2.2.1 t i a).2))
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
    refine ⟨fun h => hy (congrFun h i₀), fun a => (eqOrNeInvZeroEq z (hJLeIsLocalRing _ _ _) (hJi _ _ _) (e a).2).2,
      fun a i => (eqOrNeInvZeroEq z (hum _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
      fun l w => e.symm ⟨(addBoundGt w, aI w, l), hgIImpl w l⟩, fun l w => e.symm ⟨(tFImpl w, relIntermediateField w, l), constantHImpl w l⟩,
      ?_, ?_, ?_⟩
    · rw [← (mvPolynomialIdentity_3 z P.x hx (P.g j₀)).2]
      exact (eqOrNeInvZeroEq z (mvPolynomialIdentity_3 z P.x hx (P.g j₀)).1 hgi hMulLeAdd).2
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbIImpl w i
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbF w i
    · intro w hR hM l i
      simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end Arithmetic.V.EffectiveForm.HeightBounds
