module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private theorem mulLePow_3 (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem powBoundInProof_6 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le (mulLePow_3 hG) hij b')

private theorem powBoundInProof_95 {G' : ℕ → ℕ} (h : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) :
    G^[k] b ≤ G' b :=
  (powBoundInProof_6 h.1 hk le_rfl).trans (h.2 b)

private theorem addLeMul_2 (hG : ValuationCondition G) {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    x + y ≤ G m := by
  have : x + y ≤ (m + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m))

private theorem addBound_639 (hG : ValuationCondition G) (g : ℕ) : g * g + g ≤ G g := by
  have : g * g + g ≤ (g + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g))

private theorem powBoundInProof_1427 (hG : ValuationCondition G) {g a b : ℕ} (ha : a ≤ g) (hb : b ≤ g) :
    a + b ^ a ≤ G g := by
  have h1 : b ^ a ≤ (g + 2) ^ g :=
    (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) ha)
  have h2 : a ≤ (g + 2) ^ g :=
    (ha.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) g)
  calc a + b ^ a ≤ 2 * (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (g + 2) ^ (g + 2) := by ring
    _ ≤ G g := hG.2 g

end Bounds

section PairFilterLogUpdateCommData

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ} (h : g ≤ g')
    (ha : AlgOfSize g y a) : AlgOfSize g' y a :=
  let ⟨H, h0, hb, hz⟩ := ha
  ⟨H, h0, boundedDegree h hb, hz⟩

private theorem sizedInProof {g g' : ℕ} (h : g ≤ g') {X : FieldCharZeroCharZeroContractionData} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hs : SizedImpl g X y c w) :
    SizedImpl g' X y c w :=
  ⟨hs.indep, hs.base, hs.top, hs.card_le.trans h, fun j => algOfSize h (hs.size.1 j),
    fun l => algOfSize h (hs.size.2.1 l), fun i => algOfSize h (hs.size.2.2 i)⟩

private theorem specialisesInProof_4 {τ κ K F : Type} [CommRing K] [CommRing F] {w : τ → K} {w' : τ → F}
    (h : Specialises w w') (f : κ → τ) : Specialises (w ∘ f) (w' ∘ f) := fun P hP => by
  rw [← aeval_rename] at hP ⊢
  exact h _ hP

private theorem mvPolynomialIdentity_7 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval x P) = aeval (f ∘ x) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (f := x) f.toIntAlgHom) P

private theorem matrixEqAeval_5 {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → R) :
    (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det =
      aeval x (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det := by
  rw [AlgHom.map_det]
  rfl

end PairFilterLogUpdateCommData

section Point
variable {K F : Type} [Field K] [Field F]

private lemma pointEq (z : PointImpl K F) {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold PointImpl.val
  simp [ha]

private lemma valueEqZero_2 (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z (zero_mem z.A)]
  exact map_zero z.φ

private lemma valuationEqOne (z : PointImpl K F) : z.val 1 = 1 := by
  rw [pointEq z (one_mem z.A)]
  exact map_one z.φ

private lemma padicValIntIdentity (z : PointImpl K F) (m : ℤ) : z.val (m : K) = m := by
  rw [pointEq z (intCast_mem z.A m)]
  have : (⟨(m : K), intCast_mem z.A m⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma addNePadicValRat (z : PointImpl K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [pointEq z (add_mem ha hb), pointEq z ha, pointEq z hb, ← map_add]
  rfl

private lemma algebraMapInProof_2 (z : PointImpl K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [pointEq z (mul_mem ha hb), pointEq z ha, pointEq z hb, ← map_mul]
  rfl

private lemma eqOrNeInvZeroEq (z : PointImpl K F) {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [valueEqZero_2]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← algebraMapInProof_2 z ha ha', mul_inv_cancel₀ h0, valuationEqOne]

private lemma algebraMapEqSum (z : PointImpl K F) {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_2, zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [addNePadicValRat z (hf a) ih.1, ih.2]⟩

private lemma mvPolynomialIdentity_3 (z : PointImpl K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A)
    (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A m, padicValIntIdentity z m⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [addNePadicValRat z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (hw i), by rw [algebraMapInProof_2 z hp.1 (hw i), hp.2]⟩

private lemma detEqMatrix (z : PointImpl K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hd : M.det = (N.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  refine ⟨hd ▸ N.det.2, ?_⟩
  rw [hd, pointEq z N.det.2, RingHom.map_det]
  congr 1
  ext i j
  simp [N, pointEq z (hM i j)]

end Point

private theorem logPos_24 (F : Type) [Field F] [NumberField F] :
    0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a :=
  div_nonneg (zero_le_logHeight₁ a) (Nat.cast_nonneg _)

section Tangent
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

private theorem tangentGt_3 {K L : Type} [Field K] [Field L] (f : K →+* L)
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} {v : σ → σ ⊕ ν → K} (h : TangentImpl ρ x v) :
    TangentImpl ρ (f ∘ x) fun s l => f (v s l) := by
  obtain ⟨h0, hdetImpl, hSpanGtWithLp, hsum⟩ := h
  refine ⟨fun i => by rw [← mvPolynomialIdentity_7, h0, map_zero], ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [matrixEqAeval_5, ← mvPolynomialIdentity_7, ← matrixEqAeval_5]
    exact (map_ne_zero f).2 hdetImpl
  · beta_reduce
    rw [hSpanGtWithLp]
    split_ifs <;> simp
  · simp_rw [← mvPolynomialIdentity_7, ← map_mul, ← map_sum, hsum, map_zero]

variable {K F : Type} [Field K] [Field F]

private theorem tangentGt_4 (z : PointImpl K F) {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x' : σ ⊕ ν → K}
    {v' : σ → σ ⊕ ν → K} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (hx : ∀ l, x' l ∈ z.A)
    (hvImpl : ∀ s l, v' s l ∈ z.A) (hxv : ∀ l, z.val (x' l) = x l) (ht' : TangentImpl ρ x' v')
    (ht : TangentImpl ρ x v) :
    TangentImpl ρ x fun s l => z.val (v' s l) := by
  have hx' : (fun l => z.val (x' l)) = x := funext hxv
  refine ⟨ht.1, ht.2.1, fun s t => ?_, fun s i => ?_⟩
  · beta_reduce
    rw [ht'.2.2.1]
    split_ifs
    exacts [valuationEqOne z, valueEqZero_2 z]
  · have hP : ∀ l, aeval x' (pderiv l (ρ i)) ∈ z.A ∧
        z.val (aeval x' (pderiv l (ρ i))) = aeval x (pderiv l (ρ i)) := fun l => by
      rw [← hx']
      exact mvPolynomialIdentity_3 z x' hx _
    have hs := algebraMapEqSum z Finset.univ (fun l => v' s l * aeval x' (pderiv l (ρ i)))
      fun l => mul_mem (hvImpl s l) (hP l).1
    rw [ht'.2.2.2 s i, valueEqZero_2] at hs
    rw [hs.2]
    exact Finset.sum_congr rfl fun l _ => by rw [algebraMapInProof_2 z (hvImpl s l) (hP l).1, (hP l).2]

private theorem matrixDetIdentity_10 (z : PointImpl K F) {ι : Type} {x' : ι → K} {v' : σ → ι → K} {x : ι → F}
    {v : σ → ι → F} (hx : ∀ l, x' l ∈ z.A) (hinv : ∀ l, (x' l)⁻¹ ∈ z.A) (hvImpl : ∀ s l, v' s l ∈ z.A)
    (hxv : ∀ l, z.val (x' l) = x l) (hvv : ∀ s l, z.val (v' s l) = v s l) (I : σ → ι) :
    z.val (matrixDet_3 x' v' I) = matrixDet_3 x v I := by
  have hM : ∀ s t, (Matrix.of fun s t => v' s (I t) / x' (I t)) s t ∈ z.A := fun s t => by
    simp only [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (hvImpl _ _) (hinv _)
  rw [matrixDet_3, (detEqMatrix z _ hM).2, matrixDet_3]
  congr 1
  ext s t
  simp only [Matrix.map_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [algebraMapInProof_2 z (hvImpl _ _) (hinv _), eqOrNeInvZeroEq z (hx _) (hinv _), hxv, hvv]

end Tangent

theorem basisBGt : EffectiveFormLiftCondition_4 := by
  intro basis G G' hL bGt quot fib point small g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v
    c hvImpl hat hContradiction hdisc hc
  classical
  have hG := hL.1
  obtain ⟨algOfSizeNatAbs, mvPolynomialDistinct, dependent, -, -, -, -, -, norm, -⟩ := bGt
  obtain ⟨X, c', x', T, hT, heightLeFinrank, hspec, hzeroImpl⟩ := fib g σ ν F ρ S x v c hcard hρ hS hvImpl hat
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := S.U ⊕ S.T, y := S.vEqAlgebraicIndependent c' (x' ∘ .inl), indep := heightLeFinrank.indep }
  have hσ : card σ ≤ g := by
    have := Fintype.card_sum (α := σ) (β := ν)
    omega
  have hAlgOfSizeEqSize : ∀ l, AlgOfSize (G g) E.y (x' l) := heightLeFinrank.size.2.1
  have hcardImpl := heightLeFinrank.card_le
  have hDerivativeIdentity_2 : g ≤ G g := mulLePow_3 hG g
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · left
    obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ :=
      dependent E (G g) σ (x' ∘ .inl) ⟨by simp only [E]; omega, by omega, fun s => hAlgOfSizeEqSize _⟩ hind
    exact ⟨H, hH0, boundedDegree (powBoundInProof_95 hL (k := 2) (by norm_num) g) boundedDegree_138,
      specialisesInProof_4 hspec (Sum.inr ∘ Sum.inl) H cardFinset⟩
  let K₀ := gen x'
  let x'' : σ ⊕ ν → K₀ := fun l => ⟨x' l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  let ι : K₀ →+* X.K := algebraMap K₀ X.K
  have htop : gen x'' = ⊤ := K₀.lift_injective (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl)
  have hsx : Specialises x' x := specialisesInProof_4 hspec Sum.inr
  have hMatrixDistinct_15 : (Matrix.of fun i j => aeval x'' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h0
    apply hvImpl.2.1
    rw [matrixEqAeval_5] at h0 ⊢
    refine hsx _ ?_
    have := congrArg ι h0
    rwa [mvPolynomialIdentity_7, map_zero] at this
  obtain ⟨aevalEqPolynomial, htan⟩ := basis σ ν K₀ ρ x'' htop
    (fun i => ι.injective (by rw [mvPolynomialIdentity_7, map_zero]; exact hzeroImpl i)) hMatrixDistinct_15
    (AlgebraicIndependent.of_comp K₀.val hind)
  have hCoordIdentity_2 : ι ∘ x'' = x' := funext fun l => rfl
  let v' : σ → σ ⊕ ν → X.K := fun s l => ι (aevalEqPolynomial s (x'' l))
  have hAevalIdentity_33 : TangentImpl ρ x' v' := hCoordIdentity_2 ▸ tangentGt_3 ι htan
  obtain ⟨-, polynomialAeval_26, hjqImpl⟩ := quot g σ ν X.K ρ x' v' hcard hρ hAevalIdentity_33
  have hAlgOfSizeIdentity_56 : ∀ s l, AlgOfSize (G (G g)) E.y (v' s l) :=
    fun s l => (mvPolynomialDistinct E (G g) (σ ⊕ ν)).1 x' _ hAlgOfSizeEqSize (polynomialAeval_26 s l)
  have hAlgOfSizeIdentity_28 : ∀ I, AlgOfSize (G (G g)) E.y (matrixDet_3 x' v' I) :=
    fun I => (mvPolynomialDistinct E (G g) (σ ⊕ ν)).1 x' _ hAlgOfSizeEqSize (hjqImpl I)
  have hAlgOfSizeIdentity_8 : ∀ l, AlgOfSize (G (G g)) E.y (x' l)⁻¹ :=
    fun l => (algOfSizeNatAbs E (G g) _ _ (hAlgOfSizeEqSize l) (hAlgOfSizeEqSize l)).2.2.2.1
  let B := {I : σ → σ ⊕ ν // matrixDet_3 x' v' I ≠ 0}
  let e := Fintype.equivFin σ
  let valuationStrictBound_6 := aevalEqPolynomial.reindex e
  let u : B → Fin (card σ) → K₀ := fun β i => x'' (β.1 (e.symm i))
  have hjacImpl : ∀ β : B, ι (matrixDet_2 valuationStrictBound_6 (u β)) = matrixDet_3 x' v' β.1 := by
    intro β
    rw [matrixDet_2, matrixDet_3, RingHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext a i
    simp [valuationStrictBound_6, u, v', x'', ι, Basis.reindex_apply, map_div₀]
  have hB : card σ + card B ≤ G (G g) := by
    have h1 : card B ≤ card (σ ⊕ ν) ^ card σ :=
      (Fintype.card_subtype_le _).trans Fintype.card_fun.le
    have h2 := powBoundInProof_1427 hG hσ hcard
    have h3 := mulLePow_3 hG (G g)
    omega
  have hFG : (⊤ : IntermediateField ℚ K₀).FG := by
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  obtain ⟨𝒢, h𝒢, finsuppSingle_53⟩ := small (G (G g)) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) E.y c' x'
    (sizedInProof (mulLePow_3 hG _) heightLeFinrank) K₀ hFG ι (card σ) valuationStrictBound_6 (fun i => x'' (.inl (T i)))
    (funext hT) B u hB
    (fun a i => algOfSize (mulLePow_3 hG _) (hAlgOfSizeEqSize _))
    fun a => ⟨fun h0 => a.2 (by rw [← hjacImpl, h0, map_zero]), by rw [hjacImpl]; exact hAlgOfSizeIdentity_28 _⟩
  let 𝒢' : Finset X.K := 𝒢 ∪ Finset.univ.image (fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪
    Finset.univ.image fun l => (x' l)⁻¹
  have h1 : G g ≤ G (G g) := mulLePow_3 hG _
  have h2 : G (G g) ≤ G (G (G g)) := mulLePow_3 hG _
  have h3 : G (G (G g)) ≤ G (G (G (G g))) := mulLePow_3 hG _
  have valuationCondition_94 : FormsNcardCondition (G (G (G (G g)))) E.y 𝒢' := by
    refine ⟨?_, fun f hf => ?_⟩
    · have k1Impl := Finset.card_union_le (𝒢 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
        (Finset.univ.image fun l => (x' l)⁻¹)
      have k2Impl := Finset.card_union_le 𝒢 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      have k3 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν))))
        (f := fun p => v' p.1 p.2)
      have k4 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
      simp only [Finset.card_univ, Fintype.card_prod] at k3 k4
      have k5 := Nat.mul_le_mul hσ hcard
      have k6 := addBound_639 hG g
      have frameInProof_6 : 𝒢'.card ≤ G (G (G g)) + G (G (G g)) := by linarith [h𝒢.1]
      exact frameInProof_6.trans (addLeMul_2 hG le_rfl le_rfl)
    · simp only [𝒢', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
      · exact algOfSize h3 (h𝒢.2 f hf)
      · exact algOfSize (h2.trans h3) (hAlgOfSizeIdentity_56 _ _)
      · exact algOfSize (h2.trans h3) (hAlgOfSizeIdentity_8 _)
  have hfam : E.FamImpl (G (G (G (G g)))) (Sum.elim c' x') := by
    refine ⟨by simp only [E]; omega, by simp only [Fintype.card_sum] at hcardImpl ⊢; omega, ?_⟩
    rintro (j | l)
    · exact algOfSize (h1.trans (h2.trans h3)) (heightLeFinrank.size.1 j)
    · exact algOfSize (h1.trans (h2.trans h3)) (hAlgOfSizeEqSize l)
  obtain ⟨h, coneInProof_47, listHeightLog, hptImpl⟩ := point E _ (S.γ ⊕ (σ ⊕ ν)) (Sum.elim c' x') 𝒢' hfam heightLeFinrank.top valuationCondition_94
  by_cases hh : aeval (Sum.elim c x) h = 0
  ·
    right; left
    let matrixInProof_24 : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hTm : Sum.elim c' x' ∘ matrixInProof_24 = E.y := by
      funext j
      rcases j with j | j <;> rfl
    have hw : ∀ l, AlgOfSize (G (G (G (G (G g))))) E.y (Sum.elim c' x' l) := by
      have h4 := mulLePow_3 hG (G (G (G (G g))))
      rintro (j | l)
      · exact algOfSize (h1.trans (h2.trans (h3.trans h4))) (heightLeFinrank.size.1 j)
      · exact algOfSize (h1.trans (h2.trans (h3.trans h4))) (hAlgOfSizeEqSize l)
    obtain ⟨H, hH0, boundedDegree_138, hH⟩ := norm E _ _ (Sum.elim c' x') matrixInProof_24 h hTm hw coneInProof_47 listHeightLog
    refine ⟨H, hH0, boundedDegree (powBoundInProof_95 hL (k := 6) (by norm_num) g) boundedDegree_138, ?_⟩
    have transcendentalAlgebraMap_9 : Sum.elim c x ∘ matrixInProof_24 = S.vEqAlgebraicIndependent c (x ∘ .inl) := by
      funext j
      rcases j with j | j <;> rfl
    rw [← transcendentalAlgebraMap_9]
    exact hH F (Sum.elim c x) hspec hh
  obtain ⟨z, hHbmax, hzw⟩ := hptImpl F (Sum.elim c x) hspec hh
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hzw (.inr l)).1
  have hxv : ∀ l, z.val (x' l) = x l := fun l => (hzw (.inr l)).2
  have hcvImpl : ∀ j, z.val (c' j) = c j := fun j => (hzw (.inl j)).2
  have algebraMapInProof_153 : ∀ s l, v' s l ∈ z.A := fun s l => hHbmax _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s, l)))))
  have hMulEqMatrix : ∀ l, (x' l)⁻¹ ∈ z.A :=
    fun l => hHbmax _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hvv : ∀ s l, z.val (v' s l) = v s l := fun s l => congrFun (congrFun
    ((quot g σ ν F ρ x v hcard hρ hvImpl).1 _ (tangentGt_4 z hxA algebraMapInProof_153 hxv hAevalIdentity_33 hvImpl)) s) l
  have hOneBound_32 : ∀ I, z.val (matrixDet_3 x' v' I) = matrixDet_3 x v I :=
    matrixDetIdentity_10 z hxA hMulEqMatrix algebraMapInProof_153 hxv hvv
  obtain ⟨a, b, ha, hb, hlt⟩ := hContradiction
  have hmemB : ∀ I, matrixDet_3 x v I ≠ 0 → matrixDet_3 x' v' I ≠ 0 :=
    fun I hI h0 => hI (by rw [← hOneBound_32, h0, valueEqZero_2])
  let a' : InfinitePlace F → B := fun w => ⟨a w, hmemB _ (ha w)⟩
  let b' : FinitePlace F → B := fun w => ⟨b w, hmemB _ (hb w)⟩
  have hframe :
      infinitePlaceMult (fun β => z.val (ι (matrixDet_2 valuationStrictBound_6 (u β)))) (fun β i => z.val (ι (u β i))) a' b' =
      infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b := by
    have k1Impl : ∀ β : B, z.val (ι (matrixDet_2 valuationStrictBound_6 (u β))) = matrixDet_3 x v β.1 :=
      fun β => by rw [hjacImpl, hOneBound_32]
    have k2Impl : ∀ (β : B) (w : FinitePlace F),
        (∃ i, w (z.val (ι (u β i))) ≠ 1) ↔ ∃ s, w (x (β.1 s)) ≠ 1 := fun β w => by
      change (∃ i, w (z.val (x' (β.1 (e.symm i)))) ≠ 1) ↔ _
      simp only [hxv]
      exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨s, hs⟩ => ⟨e s, by simpa using hs⟩⟩
    simp only [infinitePlaceMult, k1Impl, a', b']
    refine congrArg (fun t => _ + t) (finsum_congr fun w => ?_)
    by_cases hw : ∃ s, w (x (b w s)) ≠ 1
    · rw [ite_eq_left ((k2Impl (b' w) w).2 hw), ite_eq_left hw]
    · rw [ite_eq_right (mt (k2Impl (b' w) w).1 hw), ite_eq_right hw]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hDMemJ : (finrank ℚ F : ℝ) * ∑ l, ht (x l) = ∑ l, logHeight₁ (x l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [ht]; field_simp
  have hxJ : ∀ l, ht (x l) ≤ ∑ l, ht (x l) :=
    fun l => Finset.single_le_sum (fun l _ => valueNonneg_2 (x l)) (Finset.mem_univ l)
  generalize ∑ l, ht (x l) = J at hdisc hc hDMemJ hxJ ⊢
  have hfr : (finrank ℚ F : ℝ) * J ≤ ((G (G g) : ℕ) + 1 : ℝ) *
      infinitePlaceMult (fun β => z.val (ι (matrixDet_2 valuationStrictBound_6 (u β)))) (fun β i => z.val (ι (u β i))) a' b' := by
    rw [hframe, hDMemJ]
    have k1Impl : (0 : ℝ) ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
    have k2Impl : (g : ℝ) + 1 ≤ (G (G g) : ℕ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hDerivativeIdentity_2.trans h1) 1
    have k3 : ∑ l, logHeight₁ (x l) <
        ((g : ℝ) + 1) * infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity)] at hlt
      exact hlt
    have k4 : 0 ≤ infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith
  have hr0 : 0 < r := by
    by_contra hneg
    push Not at hneg
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hFInProof : G (G (G g) + g') ≤ G' g' := by
    have k1Impl : G (G g) ≤ G (G g') := powBoundInProof_6 hG (i := 2) le_rfl (by omega)
    have k2Impl : g' ≤ G (G g') := powBoundInProof_6 hG (i := 0) (j := 2) (by norm_num) le_rfl
    exact (hG.1 (addLeMul_2 hG k1Impl k2Impl)).trans (powBoundInProof_95 hL (k := 4) (by norm_num) g')
  have hPowEqPowBound : (G (G (G g) + g') : ℝ) ≤ G' g' := by exact_mod_cast hFInProof
  obtain ⟨H, hH0, coeffInProof_60, hHc, cardFinset⟩ := finsuppSingle_53 F (G (G g) + g') r (by omega)
    (by push_cast; nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]) z J
    (fun f hf => hHbmax f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    ((mul_le_mul_of_nonneg_right hPowEqPowBound (logPos_24 F).le).trans hdisc)
    (fun j => by rw [hcvImpl]; exact (mul_le_mul_of_nonneg_right hPowEqPowBound (valueNonneg_2 _)).trans (hc j))
    (fun l => by rw [hxv]; exact hxJ l)
    a' b' hfr
  right; right
  refine ⟨rename T H, fun h0 => hH0 (rename_injective _ T.injective (by rw [h0, map_zero])),
    (totalDegree_rename_le T H).trans
      (coeffInProof_60.trans (powBoundInProof_95 hL (k := 3) (by norm_num) g)),
    fun α => ?_, ?_⟩
  · obtain ⟨β, rfl⟩ : ∃ β, Finsupp.mapDomain T β = α := ⟨Finsupp.mapDomain T.symm α, by
      rw [← Finsupp.mapDomain_comp, T.self_comp_symm, Finsupp.mapDomain_id]⟩
    rw [coeff_rename_mapDomain T T.injective]
    exact hHc β
  · rw [eval_rename]
    convert cardFinset using 3
    funext i
    simp [hT, hxv]

end Arithmetic.V.EffectiveForm.Field
