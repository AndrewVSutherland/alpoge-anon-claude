import P.MumfordTateHeights.ThetaValueBounds.Ext

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix SiegelModularVarieties

def IBImpl {m n : Type} (Y k : ℕ) (M : Matrix m n ℚ) : Prop := ∀ i j, ∃ z : ℤ, |z| ≤ (Y + 2) ^ k ∧ (z : ℚ) = M i j
section
variable {l m n : Type} {Y a b : ℕ} {A B : Matrix m n ℚ}
theorem IBImpl.mono (h : IBImpl Y a A) (hab : a ≤ b) : IBImpl Y b A := fun i j =>
  (h i j).imp fun _ hz => ⟨hz.1.trans (pow_le_pow_right₀ (by omega) hab), hz.2⟩
theorem IBImpl.aevalIff : IBImpl Y a (0 : Matrix m n ℚ) := fun _ _ => ⟨0, abs_zero.trans_le (by positivity), rfl⟩
theorem IBImpl.ackMembership [DecidableEq m] : IBImpl Y 0 (1 : Matrix m m ℚ) := fun i j => by
  by_cases h : i = j
  · exact ⟨1, by simp, by rw [h, Matrix.one_apply_eq, Int.cast_one]⟩
  · exact ⟨0, by simp, by simp [h]⟩
theorem IBImpl.existsCharZeroIsAlgClosed (h : IBImpl Y a A) : IBImpl Y a (-A) := fun i j => by
  obtain ⟨z, h1, h2⟩ := h i j
  exact ⟨-z, by rwa [abs_neg], by rw [Int.cast_neg, h2, Matrix.neg_apply]⟩
theorem IBImpl.algebraicIndependentEqZero (h : IBImpl Y a A) : IBImpl Y a Aᵀ := fun i j => h j i
theorem IBImpl.smul {z : ℤ} (hz : |z| ≤ (Y + 2) ^ a) (h : IBImpl Y b A) : IBImpl Y (a + b) ((z : ℚ) • A) := fun i j => by
  obtain ⟨y, h1, h2⟩ := h i j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, Matrix.smul_apply, smul_eq_mul]⟩
theorem IBImpl.mprInProof [Fintype l] {f : l → Matrix m n ℚ} (h : ∀ k, IBImpl Y a (f k)) : IBImpl Y (Fintype.card l + a) (∑ k, f k) := fun i j => by
  choose z h1 h2 using fun k => h k i j
  refine ⟨∑ k, z k, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h1 k).trans ?_),
    by simp only [Int.cast_sum, h2, Matrix.sum_apply]⟩
  rw [nsmul_eq_mul, pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Nat.lt_pow_self (by omega : 1 < Y + 2)).le
theorem IBImpl.add (h : IBImpl Y a A) (h' : IBImpl Y a B) : IBImpl Y (2 + a) (A + B) := by
  simpa using IBImpl.mprInProof (f := ![A, B]) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem IBImpl.mul [Fintype m] {A : Matrix l m ℚ} (h : IBImpl Y a A) (h' : IBImpl Y b B) : IBImpl Y (Fintype.card m + (a + b)) (A * B) := by
  rw [show A * B = ∑ k, of fun i j => A i k * B k j by ext; simp [Matrix.mul_apply, Matrix.sum_apply]]
  refine IBImpl.mprInProof fun k i j => ?_
  obtain ⟨z, h1, h2⟩ := h i k
  obtain ⟨y, h3, h4⟩ := h' k j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, h4, of_apply]⟩
theorem IBImpl.J (g : ℕ) : IBImpl Y 0 (J (Fin g) ℚ) := by
  rintro (i | i) (j | j)
  exacts [IBImpl.aevalIff i j, IBImpl.ackMembership.existsCharZeroIsAlgClosed i j, IBImpl.ackMembership i j, IBImpl.aevalIff i j]
theorem IBImpl.int {z : Matrix m n ℤ} (h : ∀ i j, |z i j| ≤ Y) : IBImpl Y 1 (z.map Int.cast) := fun i j =>
  ⟨z i j, by have := h i j; rw [pow_one]; omega, rfl⟩
theorem IBImpl.detEqFromCols {g r : ℕ} (d : ℚ) {x : matrixSymplecticGroup g ℚ} {v : OptimalSubvarieties.subringInProof_9 g r ℚ} {v' S c e} (h1 : IBImpl Y a (d • x)) (h2 : IBImpl Y a (d • v))
    (h3 : IBImpl Y a (d • v')) (h4 : IBImpl Y a (d • S)) (h5 : IBImpl Y a (d • c)) (h6Impl : IBImpl Y a (d • e)) :
    IBImpl Y a (d • detEqFromCols x v v' S c e) := fun i j => by
  have h0 : ∃ z : ℤ, |z| ≤ (Y + 2) ^ a ∧ (z : ℚ) = d • (0 : ℚ) := ⟨0, abs_zero.trans_le (by positivity), by simp⟩
  show ∃ z : ℤ, _ ∧ _ = d • fromBlocks x (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 e) ((e3Impl g r).symm i) ((e3Impl g r).symm j)
  rcases (e3Impl g r).symm i with i | i | i <;> rcases (e3Impl g r).symm j with j | j | j
  exacts [h1 i j, h0, h2 i j, h3 i j, h5 i j, h4 i j, h0, h0, h6Impl i j]
theorem IBImpl.mulMembership {g r q q' : ℕ} {v : OptimalSubvarieties.subringInProof_9 g r ℤ} {s : subalgebraInProof_3 r ℤ} (h0 : 0 < q) (hq : q ≤ Y) (h0Impl : 0 < q') (hq' : q' ≤ Y)
    (hvImpl : ∀ i j, |v i j| ≤ Y) (hs : ∀ i j, |s i j| ≤ Y) :
    IBImpl Y (2 * Fintype.card (idealMvPowerSeries_2 g) + 7) ((2 * q * q * q' : ℚ) • mulMembership 1 (algebraMapIdentity_5 q v) (algebraMapIdentity_5 q' s)) := by
  have e : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have e' : (q' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h0Impl.ne'
  have s1 : ∀ {m n : Type} {a : ℕ} {A : Matrix m n ℚ} (x : ℕ), x ≤ Y + 2 → IBImpl Y a A → IBImpl Y (1 + a) ((x : ℚ) • A) :=
    fun x hx h => IBImpl.smul (z := x) (by rw [pow_one, Nat.abs_cast]; exact_mod_cast hx) h
  have s2 : ∀ (m : Type) [DecidableEq m], IBImpl Y (2 * Fintype.card (idealMvPowerSeries_2 g) + 7) ((2 * q * q * q' : ℚ) • (1 : Matrix m m ℚ)) :=
    fun m _ => by
      simpa only [mul_smul, Nat.cast_ofNat] using
        (s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (s1 q' (by omega) IBImpl.ackMembership)))).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  have s3Impl : IBImpl Y 4 ((2 * q * q * q' : ℚ) • algebraMapIdentity_5 q v) := by
    convert s1 2 (by omega) (s1 q (by omega) (s1 q' (by omega) (IBImpl.int hvImpl))) using 1
    simp only [algebraMapIdentity_5, smul_smul]
    congr 1
    push_cast
    field_simp
  refine IBImpl.detEqFromCols _ (s2 _) (s3Impl.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) ?_ ?_ (s2 _) (s2 _)
  · rw [Matrix.mul_one, smul_neg, ← Matrix.smul_mul, ← transpose_smul]
    exact (s3Impl.algebraicIndependentEqZero.mul (IBImpl.J g)).existsCharZeroIsAlgClosed.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  · convert ((s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (IBImpl.int hs)))).mono
      (by omega : _ ≤ 2 * Fintype.card (idealMvPowerSeries_2 g) + 5)).add
        ((s1 q' (by omega) (((IBImpl.int hvImpl).algebraicIndependentEqZero.mul (IBImpl.J g)).mul (IBImpl.int hvImpl))).existsCharZeroIsAlgClosed.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) using 1
    · omega
    · simp only [algebraMapIdentity_5, smul_sub, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sub_eq_add_neg]
      congr 2 <;> push_cast <;> field_simp
end

theorem sumEqW_2 {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {X : ℕ} (h : SubmoduleSpanCondition U X) :
    ∃ f : Fin (Module.finrank ℚ (Matrix m n ℚ)) → Matrix m n ℚ, (∀ i, f i ∈ U ∧ IBImpl X 1 (f i)) ∧
      ∀ w ∈ U, ∃ x : _ → ℚ, ∑ i, x i • f i = w := by
  obtain ⟨f, h1, h2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A}
  refine ⟨fun i => if h : i.1 < _ then f ⟨i, h⟩ else 0, fun i => ?_, fun w hw =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono ?_ (h2.ge (h hw)))⟩
  · dsimp only
    split_ifs with hi
    · obtain ⟨h3, B, h4, h5⟩ := h1 ⟨i, hi⟩
      exact ⟨h3, h5 ▸ IBImpl.int h4⟩
    · exact ⟨U.zero_mem, IBImpl.aevalIff⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le (Submodule.finrank_le _)⟩, dif_pos i.2⟩
theorem wMembership_14 {V M : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup M] [Module ℚ M] (W : Submodule ℚ M) (f : V → M)
    (hf : ∀ x y (t : ℚ), f x + t • f y = f (x + t • y)) {s : Set V} (h : ∀ x ∈ s, f x ∈ W) :
    ∀ x ∈ Submodule.span ℚ s, f x ∈ W := fun x hx => by
  have h0 : f 0 = 0 := by simpa using hf 0 0 1
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact h0 ▸ W.zero_mem
  | add x y _ _ hx hy => simpa only [hf, one_smul ℚ y] using W.add_mem hx (W.smul_mem 1 hy)
  | smul t x _ hx =>
    have := hf 0 x t
    rw [h0, zero_add, zero_add] at this
    exact this ▸ W.smul_mem t hx
theorem xMemSubmodule_16 (cardFactorial_4 : SubmoduleSpanCondition_6) (κ : Type) [Fintype κ] (k : ℕ) : ∃ c, ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), IBImpl X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, he⟩ := cardFactorial_4 κ
  refine ⟨(k + 2) * e, fun ε X A hA x hx => ?_⟩
  choose B h1 h2 using hA
  refine Submodule.span_mono ?_ ((he ε ((X + 2) ^ k) B 0 fun i => ⟨abs_zero.trans_le (Int.natCast_nonneg _),
    fun j => by exact_mod_cast h1 i j⟩).1 x
    fun i => by simp only [h2]; exact congrFun hx i)
  rintro _ ⟨z, h3, h4, rfl⟩
  refine ⟨funext fun i => ?_, fun i => ⟨z i, (h3 i).trans ?_, rfl⟩⟩
  · simp only [mulVec, dotProduct, ← h2, Pi.zero_apply]
    exact_mod_cast h4 i
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have h5 : (1 : ℤ) ≤ (X + 2) ^ k := one_le_pow₀ (by omega)
    have h6Impl : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
def existsMvPolynomialSingle {g r m n : ℕ} (β : Fin m → matrixSymplecticGroup g ℚ) (ω : Fin n → OptimalSubvarieties.subringInProof_9 g r ℚ) :
    Matrix ((idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ⊕ Fin n × idealMvPowerSeries_2 g × Fin r) (Fin m ⊕ Fin n × Fin n) ℚ :=
  fromBlocks (of fun p i => ((β i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * β i) p.1 p.2) 0 (of fun p i => (β i * ω p.1) p.2.1 p.2.2)
    (of fun p q => if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0)
theorem inlIff_7 {g r m n : ℕ} (β : Fin m → matrixSymplecticGroup g ℚ) (ω : Fin n → OptimalSubvarieties.subringInProof_9 g r ℚ) (z) : existsMvPolynomialSingle β ω *ᵥ z = 0 ↔
    SubringIsHomogeneousOneData (∑ i, z (.inl i) • β i) ∧ ∀ j, ∑ l, z (.inr (j, l)) • ω l = (∑ i, z (.inl i) • β i) * ω j := by
  rw [funext_iff, Sum.forall, SubringIsHomogeneousOneData, ← Matrix.ext_iff, Prod.forall, Prod.forall]
  refine and_congr (forall₂_congr fun p q => Eq.congr_left ?_) (forall_congr' fun j => ?_)
  · simp only [existsMvPolynomialSingle, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, transpose_sum, transpose_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
  · rw [← Matrix.ext_iff, Prod.forall]
    refine forall₂_congr fun p q => ?_
    simp only [existsMvPolynomialSingle, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
      Fintype.sum_prod_type_right, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, neg_mul,
      Finset.sum_neg_distrib, Pi.zero_apply, add_neg_eq_zero, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
    exact eq_comm
theorem mulMemSubmodule_33 (cardFactorial_4 : SubmoduleSpanCondition_6) (g r : ℕ) : ∃ c, ∀ (𝔩 : Submodule ℚ (matrixSymplecticGroup g ℚ)) (U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (X : ℕ),
    SubmoduleSpanCondition 𝔩 X → SubmoduleSpanCondition U X → ∀ a ∈ 𝔩, SubringIsHomogeneousOneData a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ SubringIsHomogeneousOneData a ∧ ∀ w ∈ U, a * w ∈ U) ∧ IBImpl X c a} := by
  obtain ⟨c, hc⟩ := xMemSubmodule_16 cardFactorial_4 (Fin (Module.finrank ℚ (matrixSymplecticGroup g ℚ)) ⊕
    Fin (Module.finrank ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) × Fin (Module.finrank ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ))) (Fintype.card (idealMvPowerSeries_2 g) + 3)
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (matrixSymplecticGroup g ℚ))) + (c + 1), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  obtain ⟨β, hβ, hβ'⟩ := sumEqW_2 h1
  obtain ⟨ω, hω, hScIdentity_4⟩ := sumEqW_2 h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => hScIdentity_4 _ (h4 _ (hω j).1)
  have hA := inlIff_7 β ω
  refine wMembership_14 _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (existsMvPolynomialSingle β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, h6Impl⟩
    obtain ⟨h7, h8Impl⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, IBImpl.mprInProof fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := hScIdentity_4 w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← h8Impl]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, h9Impl, e⟩ := h6Impl (.inl i)
      exact e ▸ IBImpl.smul h9Impl (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.algebraicIndependentEqZero.mul (IBImpl.J g)).add ((IBImpl.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact IBImpl.aevalIff p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.existsCharZeroIsAlgClosed.mono (by omega) _ _, IBImpl.aevalIff p q]

theorem submoduleEq {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : algebraMapIdentity_5 q (-z) = -algebraMapIdentity_5 q z := by
  ext
  simp [algebraMapIdentity_5]

theorem cardFactorialCard_2 (cardFactorial_4 : SubmoduleSpanCondition_6) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) : SubmoduleSubringCondition_5 := by
  intro g r
  obtain ⟨c, hc⟩ := mulMemSubmodule_33 cardFactorial_4 g r
  refine ⟨Fintype.card (idealMvPowerSeries_2 (g + r)) + (Fintype.card (idealMvPowerSeries_2 (g + r)) + (2 * Fintype.card (idealMvPowerSeries_2 g) + 7 + (Fintype.card (idealMvPowerSeries_2 g) + c + 1)) +
    (2 * Fintype.card (idealMvPowerSeries_2 g) + 7)), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl _ h A hA => ?_⟩
  have g1 := IBImpl.mulMembership h5 h6Impl h7 h8Impl h9Impl h10Impl
  have g2 := IBImpl.mulMembership (v := -v₀) (s := -s₀) h5 h6Impl h7 h8Impl (by simpa using h9Impl) (by simpa using h10Impl)
  have e1 : mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q' s₀) * mulMembership 1 (algebraMapIdentity_5 q (-v₀)) (algebraMapIdentity_5 q' (-s₀)) = 1 := by
    rw [(((prodEqMul g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((prodEqMul g r).1 ℚ).2.1]
    simp [submoduleEq, bkImpl]
  rw [inv_eq_right_inv e1] at h
  generalize mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q' s₀) = G at *
  generalize mulMembership 1 (algebraMapIdentity_5 q (-v₀)) (algebraMapIdentity_5 q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (matrixSymplecticGroup (g + r) ℚ)) = W
  clear h5 h6Impl h7 h8Impl h9Impl h10Impl cardFactorial_4 prodEqMul
  have lin : ∀ (t t' u : ℚ) a a' (v v' : OptimalSubvarieties.subringInProof_9 g r ℚ) S S', G' * analyticAtIdentity t a v S * G + u • (G' * analyticAtIdentity t' a' v' S' * G) =
      G' * analyticAtIdentity (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : matrixSymplecticGroup g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ SubringIsHomogeneousOneData a ∧ ∀ w ∈ U, a * w ∈ U) → IBImpl X c a → IBImpl X 1 v →
      IBImpl X 1 S → G' * analyticAtIdentity (t : ℚ) a v S * G ∈ W := fun t a v hvImpl S hS ht ha b1Impl b2Impl b3Impl => by
    have b4Impl : IBImpl X (Fintype.card (idealMvPowerSeries_2 g) + c + 1) ((1 : ℚ) • analyticAtIdentity (t : ℚ) a v S) := by
      refine IBImpl.detEqFromCols 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [b1Impl.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), b2Impl.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (b2Impl.algebraicIndependentEqZero.mul (IBImpl.J g)).existsCharZeroIsAlgClosed.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), b3Impl.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (IBImpl.smul (a := 0) ht IBImpl.ackMembership).existsCharZeroIsAlgClosed.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (IBImpl.smul (a := 0) ht IBImpl.ackMembership).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B pointSubmoduleLePow phiInProof using (g2.mul b4Impl).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at phiInProof
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, hvImpl, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast pointSubmoduleLePow i j, Matrix.ext phiInProof⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : matrixSymplecticGroup g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ SubringIsHomogeneousOneData (0 : matrixSymplecticGroup g ℚ) ∧ ∀ w ∈ U, (0 : matrixSymplecticGroup g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [SubringIsHomogeneousOneData], fun w _ => by simp⟩
  obtain ⟨t, a, v, hvImpl, S, hS, e, p1, ⟨b, hb, p2⟩, p3Impl⟩ := (h A).1 hA
  have w1Impl := wMembership_14 W (fun a => G' * analyticAtIdentity 0 a (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 IBImpl.aevalIff IBImpl.aevalIff) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 p3Impl)
  have w2Impl := wMembership_14 W (fun v => G' * analyticAtIdentity 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 IBImpl.aevalIff (IBImpl.int hB) IBImpl.aevalIff) v (h3 hvImpl)
  have submoduleExpSym := wMembership_14 W (fun S => G' * analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 IBImpl.aevalIff IBImpl.aevalIff (IBImpl.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem w1Impl (W.smul_mem 1 w2Impl)) (W.smul_mem 1 submoduleExpSym))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 IBImpl.aevalIff IBImpl.aevalIff IBImpl.aevalIff))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this

end OptimalSubvarieties.ThetaValueBounds
