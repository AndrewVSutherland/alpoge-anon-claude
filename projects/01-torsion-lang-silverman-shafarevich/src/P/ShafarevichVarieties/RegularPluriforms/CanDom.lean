import P.ShafarevichVarieties.RegularPluriforms.IsForm

set_option autoImplicit false
noncomputable section
open MvPolynomial Set SmoothHypersurfaces

namespace ProjectiveVarieties.B.AlgebraicNumbersProjCondition_2
section one
variable {N n c : ℕ} {A K : Type} [CommRing A] [Field K]

def vandermondeGtDet {R : Type} [CommRing R] (w : Fin (n + 1) → Fin N → R) (T : Fin (n + 1) → Fin N) : R := (Matrix.of fun a b => w a (T b)).det
def padicIntDistinct {R : Type} [CommRing R] (φ : A →+* R) (x : Fin N → R) (G : Fin c → AddSubmonoidSubmoduleCarrier N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) : Fin (n + 1) → Fin N → R :=
  fun a j => eval₂ φ x (detEqUpdate G κ (μ a) (X j))

theorem ringHomMapDetEq {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (φ : A →+* R) (x : Fin N → R) (G : Fin c → AddSubmonoidSubmoduleCarrier N A) (κ : Fin c → Fin N) (μ T : Fin (n + 1) → Fin N) :
    f (vandermondeGtDet (padicIntDistinct φ x G κ μ) T) = vandermondeGtDet (padicIntDistinct (f.comp φ) (f ∘ x) G κ μ) T := by
  rw [vandermondeGtDet, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => eval₂_comp_left f φ x _)

theorem detLeVecCons (cr : MatrixMvPolynomialCondition_2) (φ : A →+* K) (x : Fin N → K) (G : Fin c → AddSubmonoidSubmoduleCarrier N A) {κ : Fin c → Fin N} {μ : Fin (n + 1) → Fin N} (inj : Function.Injective μ)
    (h : ∀ j, j ∉ range κ ↔ j ∈ range μ) (m0 : eval₂ φ x (adjugateEqPerm G id κ) ≠ 0) (w : Fin (n + 1) → Fin N → K) (t : ∀ a i, ∑ j, eval₂ φ x (pderiv j (G i)) * w a j = 0)
    (T : Fin (n + 1) → Fin N) : eval₂ φ x (adjugateEqPerm G id κ) ^ (n + 1) * vandermondeGtDet w T = vandermondeGtDet w μ * vandermondeGtDet (padicIntDistinct φ x G κ μ) T := by
  have em : eval₂ φ x (adjugateEqPerm G id κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G i))).det := RingHom.map_det (eval₂Hom φ x) _
  have condInrFilterGt : Function.Injective κ := fun a b e => by_contra fun u => m0 (em.trans (Matrix.det_zero_of_column_eq u fun i => by simp only [Matrix.of_apply, e]))
  have key : ∀ a j, eval₂ φ x (adjugateEqPerm G id κ) * w a j - ∑ b, w a (μ b) * padicIntDistinct φ x G κ μ b j = 0 := fun a => by
    have off : ∀ j ∉ range κ, eval₂ φ x (adjugateEqPerm G id κ) * w a j - ∑ b, w a (μ b) * padicIntDistinct φ x G κ μ b j = 0 := fun j u => by
      obtain ⟨b, rfl⟩ := (h j).1 u
      rw [Finset.sum_eq_single b (fun b' _ v => by rw [padicIntDistinct, (cr N c A G κ _).2.2.1 _ u, ite_eq_right fun e => v (inj e).symm, eval₂_zero, mul_zero]) (by simp), padicIntDistinct,
        (cr N c A G κ _).2.2.1 _ u, ite_eq_left rfl, mul_comm, sub_self]
    have z : ∀ b i, ∑ j, eval₂ φ x (pderiv j (G i)) * padicIntDistinct φ x G κ μ b j = 0 := fun b i => by
      have := congrArg (eval₂Hom φ x) (((cr N c A G κ (μ b)).1 (G i)).symm.trans ((cr N c A G κ (μ b)).2.1 i))
      simpa only [map_sum, map_mul, map_zero, coe_eval₂Hom, padicIntDistinct] using this
    have := Matrix.eq_zero_of_mulVec_eq_zero (em ▸ m0) (v := fun s => eval₂ φ x (adjugateEqPerm G id κ) * w a (κ s) - ∑ b, w a (μ b) * padicIntDistinct φ x G κ μ b (κ s)) (funext fun i => by
      refine (Fintype.sum_of_injective κ condInrFilterGt _ (fun j => eval₂ φ x (pderiv j (G i)) * (eval₂ φ x (adjugateEqPerm G id κ) * w a j - ∑ b, w a (μ b) * padicIntDistinct φ x G κ μ b j))
        (fun j u => mul_eq_zero_of_right _ (off j u)) fun _ => rfl).trans ?_
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (eval₂ φ x (pderiv _ _))]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, t, z, mul_zero, Finset.sum_const_zero, sub_self, Pi.zero_apply])
    intro j
    by_cases u : j ∈ range κ
    · obtain ⟨s, rfl⟩ := u
      exact congrFun this s
    · exact off j u
  rw [vandermondeGtDet, vandermondeGtDet, vandermondeGtDet, ← Matrix.det_mul, ← Fintype.card_fin (n + 1) |> congrArg (eval₂ φ x (adjugateEqPerm G id κ) ^ ·), ← Matrix.det_smul]
  exact congrArg _ (Matrix.ext fun a b => sub_eq_zero.1 (key a (T b)))

theorem inj {l : Fin N} {S : Fin n → Fin N} {κ : Fin (N - (n + 1)) → Fin N} (le : n + 1 ≤ N) (h : ∀ i, i ∈ range κ ↔ i ≠ l ∧ i ∉ range S) :
    Function.Injective (Fin.cons l S : Fin (n + 1) → Fin N) ∧ ∀ j, j ∉ range κ ↔ j ∈ range (Fin.cons l S : Fin (n + 1) → Fin N) := by
  have a : ∀ j, j ∉ range κ ↔ j ∈ range (Fin.cons l S : Fin (n + 1) → Fin N) := fun j => by
    rw [h, Fin.range_cons, mem_insert_iff]
    tauto
  refine ⟨((Fintype.bijective_iff_surjective_and_card (Sum.elim (Fin.cons l S : Fin (n + 1) → Fin N) κ)).2 ⟨fun j => ?_, by simp [le]⟩).1.comp Sum.inl_injective, a⟩
  by_cases u : j ∈ range κ
  · exact u.elim fun s e => ⟨.inr s, e⟩
  · exact ((a j).1 u).elim fun s e => ⟨.inl s, e⟩

theorem detEqFromCols {r : ℕ} (M : Fin r × Fin n → Fin r × Fin n → K) (h : ∀ u v, u.1 ≠ v.1 → M u v = 0) : (Matrix.of M).det = ∏ i, (Matrix.of fun a b => M (i, a) (i, b)).det := by
  rw [← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm _ _)]
  refine congrArg _ (Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ => ?_)
  rcases eq_or_ne i j with rfl | u
  · exact (Matrix.blockDiagonal_apply_eq (fun i => Matrix.of fun a b => M (i, a) (i, b)) a b i).symm
  · exact (h _ _ u).trans (Matrix.blockDiagonal_apply_ne (fun i => Matrix.of fun a b => M (i, a) (i, b)) a b u).symm

variable {k : Type} [Field k] [Algebra k K]
def valuationLePow_2 (D : Fin n → Derivation k K K) (x : Fin N → K) : Fin (n + 1) → Fin N → K := Fin.cons x fun a j => D a (x j)

theorem linearIndependentGtSubmodule (D : Fin n → Derivation k K K) (x : Fin N → K) {l : Fin N} (x0 : x l ≠ 0) (S : Fin n → Fin N) :
    vandermondeGtDet (valuationLePow_2 D x) (Fin.cons l S) = x l ^ (n + 1) * (Matrix.of fun a b => D a (x (S b) / x l)).det := by
  have a : (Matrix.of fun a b => D a (x (S b) / x l)).det = vandermondeGtDet (valuationLePow_2 D fun j => x j / x l) (Fin.cons l S) := by
    rw [vandermondeGtDet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [valuationLePow_2, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, div_self x0, Derivation.map_one_eq_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
    rfl
  rw [a, vandermondeGtDet, vandermondeGtDet, ← Fintype.card_fin (n + 1) |> congrArg (x l ^ ·), ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun a => D a (x l) / x l) 0 rfl fun a b => ?_
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  generalize (Fin.cons l S : Fin (n + 1) → Fin N) b = j
  cases a using Fin.cases with
  | zero => simp [valuationLePow_2, mul_div_cancel₀ _ x0]
  | succ a =>
    have := (D a).leibniz (x l) (x j / x l)
    rw [mul_div_cancel₀ _ x0, smul_eq_mul, smul_eq_mul] at this
    simp only [valuationLePow_2, Fin.cons_succ, Fin.cons_zero, this]
    field_simp

theorem aevalNeElim (D : Fin n → Derivation k K K) (φ : A →+* K) (h : ∀ a c, D a (φ c) = 0) (x : Fin N → K) {f : AddSubmonoidSubmoduleCarrier N A} {d : ℕ} (hf : f.IsHomogeneous d) (z : eval₂ φ x f = 0)
    (a : Fin (n + 1)) : ∑ j, eval₂ φ x (pderiv j f) * valuationLePow_2 D x a j = 0 := by
  cases a using Fin.cases with
  | zero =>
    have := congrArg (eval₂Hom φ x) hf.sum_X_mul_pderiv
    simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X, z, smul_zero] at this
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
  | succ a =>
    have e : ∀ g : AddSubmonoidSubmoduleCarrier N A, ∑ j, eval₂ φ x (pderiv j g) * D a (x j) = D a (eval₂ φ x g) := fun g => by
      induction g using MvPolynomial.induction_on with
      | C b => simp [h]
      | add p q hp hq => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, hp, hq]
      | mul_X p i hp =>
        simp only [Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hp]
        rw [Finset.sum_eq_single i (fun j _ u => by rw [pderiv_X_of_ne u.symm, eval₂_zero, zero_mul]) (by simp), pderiv_X_self, eval₂_one, one_mul]
    exact (e f).trans (by rw [z, map_zero])

theorem aevalEqPolynomial_2 (φ : A →+* K) {f : AddSubmonoidSubmoduleCarrier N A} {d : ℕ} (h : f.IsHomogeneous d) (t : K) (x : Fin N → K) : eval₂ φ (t • x) f = t ^ d * eval₂ φ x f := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have : ∑ i ∈ α.support, α i = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 m)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem ofRealIdentity_4 {B J : Type} [CommRing B] (f : A →+* B) (G : J → AddSubmonoidSubmoduleCarrier N A) (ι : Fin c → J) (κ : Fin c → Fin N) : adjugateEqPerm (toAffinePoint f G) ι κ = map f (adjugateEqPerm G ι κ) := by
  rw [adjugateEqPerm, adjugateEqPerm, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => pderiv_map)

theorem valuationIdentity_2 {I : Type} [Fintype I] (B : I → ℝ) (c : I → ℕ) : ∃ (B' : ℝ) (c' : ℕ), ∀ T : ℝ, 1 ≤ T → 0 ≤ B' * T ^ c' ∧ ∀ i, B i * T ^ c i ≤ B' * T ^ c' :=
  ⟨∑ i, |B i|, ∑ i, c i, fun T h => ⟨by positivity, fun i => mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    (pow_le_pow_right₀ h (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)⟩⟩

theorem fin {u m a μ a' b b' : ℂ} {t B : ℝ} (m0 : m ≠ 0) (h1 : m * a = μ * a') (h2 : m * b = μ * b') (l : ‖b‖ ≤ t) (t0 : 0 < t) (constantZeroImpl : 0 ≤ B) (h : ‖u * a'‖ * t ≤ B * ‖b'‖) : ‖u * a‖ ≤ B := by
  refine le_of_mul_le_mul_right (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 m0)) t0
  calc ‖m‖ * (‖u * a‖ * t) = ‖μ‖ * (‖u * a'‖ * t) := by rw [← mul_assoc, ← mul_assoc, ← norm_mul, ← norm_mul, mul_left_comm, h1, mul_left_comm]
    _ ≤ ‖μ‖ * (B * ‖b'‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖m‖ * (B * ‖b‖) := by rw [mul_left_comm, ← norm_mul, ← h2, norm_mul, mul_left_comm]
    _ ≤ _ := by gcongr
end one
section two
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem normBoundInProof_55 (dom : SubmoduleMvPolynomialCondition) [Algebra k ℂ] {R ι κ : Type} [CommRing R] [Algebra k R] [Finite ι] [Finite κ] (ρ : R →ₐ[k] K) (y : ι → R) (f : R) (g : κ → R)
    (h : ∀ O : ValuationSubring K, Over k O → (∀ i, ρ (y i) ∈ O) → ∃ j, O.valuation (ρ f) ≤ O.valuation (ρ (g j))) :
    ∃ (B : ℝ) (c : ℕ), ∀ (χ : R →ₐ[k] ℂ) (T : ℝ), (∀ q, ρ q = 0 → χ q = 0) → 1 ≤ T → (∀ i, ‖χ (y i)‖ ≤ T) → ∃ j, ‖χ f‖ ≤ B * T ^ c * ‖χ (g j)‖ := by
  obtain ⟨B, c, hB⟩ := dom k K ι κ _ _ _ h
  refine ⟨B, c, fun χ T z T1 hT => ?_⟩
  obtain ⟨φ, e⟩ : ∃ φ : ρ.range →ₐ[k] ℂ, ∀ q, φ (ρ.rangeRestrict q) = χ q :=
    ⟨AlgHom.liftOfSurjective _ ρ.rangeRestrict_surjective χ fun q u => z q (congrArg Subtype.val u), fun q => AlgHom.liftOfSurjective_apply _ _ _ _ q⟩
  simpa only [e] using hB ρ.range φ (fun i => ρ.rangeRestrict (y i)) (ρ.rangeRestrict f) (fun j => ρ.rangeRestrict (g j)) T (fun _ => rfl) rfl (fun _ => rfl) T1 (by simpa only [e] using hT)

theorem valuationBound_9 (submoduleInProof_54 : IsLocalRingIsHomogeneousCondition) {N n d r p : ℕ} {E A J : Type} [Field E] [CommRing A] [Fintype J] [Algebra E K] {f : A →+* E} {G : J → AddSubmonoidSubmoduleCarrier N A} {x : Fin r → Fin N → K}
    {D : Fin p ⊕ Fin r × Fin n → Derivation k K K} {ω : K} (pMemIdeal : ArithmeticHeightTransferCondition d (toAffinePoint f G) x D ω) (isHomogeneousIdentity : IsHomogeneousGenCondition n d 0 0 G) {O : ValuationSubring K} (hO : ∀ a, (algebraMap E K).comp f a ∈ O)
    (int : RangeValuationCondition (algebraMap E K) (toAffinePoint f G) x D 1 ω O) {t : Fin r → K} (t0 : ∀ i, t i ≠ 0) (s : Fin r → Fin N) : ∃ T : Fin r → Fin (n + 1) → Fin N,
      O.valuation (ω * ∏ i, (t i • x i) (s i) ^ (n + 1)) ≤ O.valuation (∏ i, vandermondeGtDet (valuationLePow_2 (fun a => D (.inr (i, a))) (t i • x i)) (T i)) := by
  choose l hl using fun i => @Finite.exists_max _ _ _ ⟨s i⟩ _ fun j => O.valuation (x i j)
  have x0 : ∀ i, x i (l i) ≠ 0 := fun i e => (pMemIdeal.on i).1 (funext fun j => O.valuation.zero_iff.1 (le_zero_iff.1 ((hl i j).trans_eq (by rw [e, map_zero]))))
  have m : ∀ i j, x i j / x i (l i) ∈ O := fun i j => (O.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (hl i j) zero_le)
  have ev : ∀ i (g : AddSubmonoidSubmoduleCarrier N A), O.subtype (eval₂ (((algebraMap E K).comp f).codRestrict O hO) (fun j => ⟨_, m i j⟩) g) = eval₂ (algebraMap E K) ((x i (l i))⁻¹ • x i) (map f g) := fun i g =>
    (eval₂_comp_left _ _ _ _).trans ((congrArg (eval₂ _ · g) (funext fun j => div_eq_inv_mul _ _)).trans (eval₂_map f _ (algebraMap E K) g).symm)
  obtain ⟨h1, -, e, γ, can⟩ := isHomogeneousIdentity
  choose S ι κ _ u c using fun i => submoduleInProof_54 N n 0 0 e d A O J (((algebraMap E K).comp f).codRestrict O hO) G γ (l i) (fun j => ⟨_, m i j⟩) h1 can (Subtype.ext (div_self (x0 i))) fun j =>
    Subtype.ext ((ev i _).trans ((aevalEqPolynomial_2 _ ((h1 j).map f) _ _).trans (mul_eq_zero_of_right _ ((pMemIdeal.on i).2 _ (Ideal.subset_span ⟨j, rfl⟩)))))
  have a := int l S ι κ fun i => ⟨c i, x0 i, m i, by rw [ofRealIdentity_4, ← ev]; exact (O.valuation_eq_one_iff _).1 (u i)⟩
  rw [pow_one, detEqFromCols _ fun u v w => by rw [Derivation.leibniz_div, pMemIdeal.detEqFromCols u _ _ w, pMemIdeal.detEqFromCols u _ _ w, smul_zero, smul_zero, sub_zero, smul_zero]] at a
  refine ⟨fun i => Fin.cons (l i) (S i), ?_⟩
  rw [Finset.prod_congr rfl fun i _ => linearIndependentGtSubmodule _ (t i • x i) (mul_ne_zero (t0 i) (x0 i)) (S i), Finset.prod_mul_distrib, map_mul, map_mul, mul_comm, map_prod, map_prod]
  refine mul_le_mul' (Finset.prod_le_prod fun i _ => ?_) (a.trans_eq (congrArg _ (Finset.prod_congr rfl fun i _ => congrArg _ (Matrix.ext fun a b => congrArg _ (mul_div_mul_left _ _ (t0 i)).symm))))
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_mul]
  exact pow_le_pow_left' (mul_le_mul' le_rfl (hl i _)) _

variable {σ : DepTauCardDepData} {A : Type} [CommRing A] [Algebra k A] (P : GenData σ A) (β : Fin σ.q)
def idealIdentity : Option (Fin σ.r × Fin σ.N) → AddSubmonoidSubmoduleCarrier σ.N' A := fun s => s.elim (P.u β) fun v => P.ψ β v.1 v.2
def matrixZMod (φ : A →ₐ[k] K) (w : Fin σ.N' → K) : MvPolynomial (Option (Fin σ.r × Fin σ.N)) A →ₐ[k] K :=
  aevalTower φ fun s => eval₂ (φ : A →+* K) w (idealIdentity P β s) / eval₂ (φ : A →+* K) w (P.h β)
variable (φ : A →ₐ[k] K) (w : Fin σ.N' → K)
theorem matrixZModIdentity : (matrixZMod P β φ w).toRingHom.comp C = (φ : A →+* K) := RingHom.ext fun _ => aevalTower_C _ _ _
theorem matrixZModIdentity_4 (i : Fin σ.r) : ((matrixZMod P β φ w).toRingHom ∘ fun j => X (some (i, j))) = P.mvPolynomialEqAeval (φ : A →+* K) β w i := funext fun _ => aevalTower_X _ _ _
theorem matrixZModEqEval (i : Fin σ.r) (f : AddSubmonoidSubmoduleCarrier σ.N A) : matrixZMod P β φ w (eval₂ C (fun j => X (some (i, j))) f) = eval₂ (φ : A →+* K) (P.mvPolynomialEqAeval (φ : A →+* K) β w i) f :=
  (eval₂_comp_left (matrixZMod P β φ w).toRingHom C (fun j => X (some (i, j))) f).trans (by rw [matrixZModIdentity, matrixZModIdentity_4])
theorem matrixZModEqProd {c : ℕ} (G : Fin σ.r → Fin c → AddSubmonoidSubmoduleCarrier σ.N A) (κ : Fin σ.r → Fin c → Fin σ.N) (μ T : Fin σ.r → Fin (σ.n + 1) → Fin σ.N) :
    matrixZMod P β φ w (∏ i, vandermondeGtDet (padicIntDistinct C (fun j => X (some (i, j))) (G i) (κ i) (μ i)) (T i)) = ∏ i, vandermondeGtDet (padicIntDistinct (φ : A →+* K) (P.mvPolynomialEqAeval (φ : A →+* K) β w i) (G i) (κ i) (μ i)) (T i) :=
  (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => (ringHomMapDetEq (matrixZMod P β φ w).toRingHom C (fun j => X (some (i, j))) (G i) (κ i) (μ i) (T i)).trans (by rw [matrixZModIdentity, matrixZModIdentity_4]))
theorem matrixZModEqEval_2 (g : MvPolynomial (Option (Fin σ.r × Fin σ.N)) A) (s : Fin σ.r → Fin σ.N) : matrixZMod P β φ w (X none * g * ∏ i, X (some (i, s i)) ^ (σ.n + 1)) =
    eval₂ (φ : A →+* K) w (P.u β) / eval₂ (φ : A →+* K) w (P.h β) * matrixZMod P β φ w g * ∏ i, P.mvPolynomialEqAeval (φ : A →+* K) β w i (s i) ^ (σ.n + 1) := by
  simp only [map_mul, map_prod, map_pow, matrixZMod, aevalTower_X]
  rfl
end two
def ContDiffPosOutBoundedContinuousData : Prop := ∀ (k L A : Type) [Field k] [Field L] [CommRing A] [Algebra k L] [Algebra k ℂ] [Algebra k A] (σ : DepTauCardDepData) (P : GenData σ A) β (j : A →ₐ[k] L) z (φ : A →ₐ[k] ℂ) w,
  (P.h β).IsHomogeneous σ.e → (∀ s, (idealIdentity P β s).IsHomogeneous σ.e) → eval₂ (j : A →+* L) z (P.h β) ≠ 0 → eval₂ (φ : A →+* ℂ) w (P.h β) ≠ 0 →
    (∀ f m, f.IsHomogeneous m → eval₂ (j : A →+* L) z f = 0 → eval₂ (φ : A →+* ℂ) w f = 0) → ∀ Q, matrixZMod P β j z Q = 0 → matrixZMod P β φ w Q = 0

theorem sMemEval (fs : InjectiveRangeCondition_4) (uniformPointsSucc : CharZeroIsAlgebraicCondition) (valuationBound_4 : CardFilterCardCondition) (submoduleInProof_54 : IsLocalRingIsHomogeneousCondition) (cr : MatrixMvPolynomialCondition_2) (kroneckerMapEqTrace : ContDiffPosOutBoundedContinuousData) (dom : SubmoduleMvPolynomialCondition) : ProjectiveVarietiesCondition_19 := by
  classical
  intro k E L J _ _ _ _ _ _ _ _ _ n r m p infinitePlaceInProof τ δ y A₀ η D ω hb hr hg N d N' d' q e' q' l S G x x₂ G' P P₂ z pMemIdeal hp hp₂
  clear hp₂
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨T, AddSubgroupMatrixWIdentityData, hT⟩ := fs _ _ _ _ _ E _ G' hp.evalEqZero_3
  obtain ⟨T', hHTInProof_6, hT'⟩ := fs _ _ _ _ _ E _ G pMemIdeal.evalEqZero_3
  refine ⟨T ∪ T', AddSubgroupMatrixWIdentityData.union hHTInProof_6, fun A τ₁ y₁ G₁ hScIdentity P₁ P₃ _ subalgebraExpSym _ hy hG hG' hP _ ⟨⟨G₀, e₀, f₀⟩, int⟩ => ?_⟩
  have ijImpl : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have smImpl := (hT A _ hScIdentity ijImpl (fun t ht => ⟨⟨t, subalgebraExpSym (.inl ht)⟩, rfl⟩) hG').2.1
  obtain ⟨h1, -, e₁, γ, can⟩ := hT' A _ G₁ ijImpl (fun t ht => ⟨⟨t, subalgebraExpSym (.inr ht)⟩, rfl⟩) hG
  subst hP hG' e₀
  obtain ⟨j, hj⟩ : ∃ j : A →ₐ[k] L, (j : A →+* L) = (algebraMap E L).comp (A.val : A →+* E) := ⟨(IsScalarTower.toAlgHom k E L).comp A.val, rfl⟩
  have argInProof {M : ℕ} (w : Fin M → L) (f : AddSubmonoidSubmoduleCarrier M A) : eval₂ (algebraMap E L) w (map (A.val : A →+* E) f) = eval₂ (j : A →+* L) w f := hj ▸ eval₂_map _ _ _ _
  have kill : ∀ u c, D (.inr u) ((j : A →+* L) c) = 0 := fun u c => hj ▸ (((uniformPointsSucc k L).2.2 E).2 p τ δ hb.basis hb.dual (D (.inr u)) c).trans
    (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ((hg.dual (.inr u) (.inl a)).trans (ite_eq_right Sum.inr_ne_inl)))
  have p1 : ∀ (K : Type) [Field K] (φ : A →+* K) β w i, eval₂ φ w (P₁.h β) ≠ 0 → P₁.mvPolynomialEqAeval φ β w i (l β i) = 1 := fun K _ φ β w i u =>
    (congrArg (eval₂ φ w · / _) (map_injective _ ijImpl ((hp.hom β).2.2 i).1)).trans (div_self u)
  have val : ∀ β, P₁.h β ≠ 0 → eval₂ (j : A →+* L) z (P₁.h β) ≠ 0 ∧ (∀ i, P₁.mvPolynomialEqAeval (j : A →+* L) β z i = (x i (l β i))⁻¹ • x i) ∧ eval₂ (j : A →+* L) z (P₁.u β) / eval₂ (j : A →+* L) z (P₁.h β) *
      (Matrix.of fun u v : Fin r × Fin n => D (.inr u) (P₁.mvPolynomialEqAeval (j : A →+* L) β z v.1 (S β v.1 v.2))).det = ω := fun β u => by
    have := hp.val β fun v => u (map_injective _ ijImpl (v.trans (map_zero _).symm))
    have e : (P₁.toAffinePoint (A.val : A →+* E)).mvPolynomialEqAeval (algebraMap E L) β z = P₁.mvPolynomialEqAeval (j : A →+* L) β z := funext fun i => funext fun a => congrArg₂ _ (argInProof _ _) (argInProof _ _)
    rw [e] at this
    exact ⟨argInProof z _ ▸ this.1, this.2.1, (congrArg (· * _) (congrArg₂ _ (argInProof _ _) (argInProof _ _))).symm.trans this.2.2⟩
  have ker : ∀ β (φ : A →ₐ[k] ℂ) w, subringInProof_3 (gen hScIdentity) (φ : A →+* ℂ) w → eval₂ (φ : A →+* ℂ) w (P₁.h β) ≠ 0 → ∀ Q, matrixZMod P₁ β j z Q = 0 → matrixZMod P₁ β φ w Q = 0 := fun β φ w g finsuppStrictBound =>
    kroneckerMapEqTrace k L A _ P₁ β j z φ w (.of_map ijImpl (hp.hom β).1) (by
      rintro (_ | s)
      exacts [.of_map ijImpl (hp.hom β).2.1, .of_map ijImpl (((hp.hom β).2.2 s.1).2 _)]) (val β fun u => finsuppStrictBound (by rw [u, eval₂_zero])).1 finsuppStrictBound fun f _ f1 f3Impl =>
        valuationBound_4 _ _ A E _ _ hScIdentity f ijImpl smImpl ((hp.specIdentity.2 _ _ (f1.map _)).2 ((argInProof z f).trans f3Impl)) ℂ φ w g
  have on : ∀ β, P₁.h β ≠ 0 → ∀ i a, eval₂ (j : A →+* L) (P₁.mvPolynomialEqAeval (j : A →+* L) β z i) (G₁ a) = 0 := fun β u i a => by
    rw [(val β u).2.1, aevalEqPolynomial_2 _ (h1 a), ← argInProof]
    exact mul_eq_zero_of_right _ ((pMemIdeal.on i).2 _ (Ideal.subset_span ⟨a, (congrFun hG a).symm⟩))
  have one : ∀ s : Fin q × (Fin r → Fin (n + 1) → Fin N) × (Fin r → Fin (N - (n + 1)) → J) × (Fin r → Fin (N - (n + 1)) → Fin N) × (Fin r → Fin N), ∃ (B : ℝ) (c : ℕ),
      ∀ (φ : A →ₐ[k] ℂ) w (R : ℝ), subringInProof_3 (gen hScIdentity) (φ : A →+* ℂ) w → eval₂ (φ : A →+* ℂ) w (P₁.h s.1) ≠ 0 → 1 ≤ R → (∀ i, ‖φ (y₁ i)‖ ≤ R) →
        (∀ i, (Function.Injective (s.2.1 i) ∧ ∀ a, a ∉ range (s.2.2.2.1 i) ↔ a ∈ range (s.2.1 i)) ∧
          eval₂ (φ : A →+* ℂ) (P₁.mvPolynomialEqAeval (φ : A →+* ℂ) s.1 w i) (adjugateEqPerm (G₁ ∘ s.2.2.1 i) id (s.2.2.2.1 i)) ≠ 0) → ∃ T : Fin r → Fin (n + 1) → Fin N,
        ‖eval₂ (φ : A →+* ℂ) w (P₁.u s.1) / eval₂ (φ : A →+* ℂ) w (P₁.h s.1) * (∏ i, vandermondeGtDet (padicIntDistinct (φ : A →+* ℂ) (P₁.mvPolynomialEqAeval (φ : A →+* ℂ) s.1 w i) (G₁ ∘ s.2.2.1 i) (s.2.2.2.1 i) (s.2.1 i))
          (Fin.cons (l s.1 i) (S s.1 i))) * ∏ i, P₁.mvPolynomialEqAeval (φ : A →+* ℂ) s.1 w i (s.2.2.2.2 i) ^ (n + 1)‖ ≤
            B * R ^ c * ‖∏ i, vandermondeGtDet (padicIntDistinct (φ : A →+* ℂ) (P₁.mvPolynomialEqAeval (φ : A →+* ℂ) s.1 w i) (G₁ ∘ s.2.2.1 i) (s.2.2.2.1 i) (s.2.1 i)) (T i)‖ := by
    rintro ⟨β, μ, ι, κ, s⟩
    by_cases valuationLtOne : P₁.h β ≠ 0 ∧ ∀ i, (Function.Injective (μ i) ∧ ∀ a, a ∉ range (κ i) ↔ a ∈ range (μ i)) ∧ eval₂ (j : A →+* L) (P₁.mvPolynomialEqAeval (j : A →+* L) β z i) (adjugateEqPerm (G₁ ∘ ι i) id (κ i)) ≠ 0
    swap
    · exact ⟨0, 0, fun φ w R g finsuppStrictBound _ _ h => (valuationLtOne ⟨fun u => finsuppStrictBound (by rw [u, eval₂_zero]), fun i => ⟨(h i).1, fun u => (h i).2
        ((matrixZModEqEval P₁ β φ w i _).symm.trans (ker β φ w g finsuppStrictBound _ ((matrixZModEqEval P₁ β j z i _).trans u)))⟩⟩).elim⟩
    obtain ⟨h0, valuationLtOne⟩ := valuationLtOne
    obtain ⟨v1, v2, v3⟩ := val β h0
    obtain ⟨B, c, hB⟩ := normBoundInProof_55 dom (matrixZMod P₁ β j z) (fun i => C (y₁ i)) (X none * (∏ i, vandermondeGtDet (padicIntDistinct C (fun a => X (some (i, a))) (G₁ ∘ ι i) (κ i) (μ i)) (Fin.cons (l β i) (S β i))) *
      ∏ i, X (some (i, s i)) ^ (n + 1)) (fun T : Fin r → Fin (n + 1) → Fin N => ∏ i, vandermondeGtDet (padicIntDistinct C (fun a => X (some (i, a))) (G₁ ∘ ι i) (κ i) (μ i)) (T i)) fun O valueEqZero_48 yo => by
        have hAlgebraMapEqRingHom : ∀ i, algebraMap E L (y i) ∈ O := fun i => hy i ▸ (RingHom.congr_fun ((matrixZModIdentity P₁ β j z).trans hj) (y₁ i)) ▸ yo i
        have t0 : ∀ i, (x i (l β i))⁻¹ ≠ 0 := fun i u => one_ne_zero ((p1 L _ β z i v1).symm.trans (by rw [v2, u, zero_smul, Pi.zero_apply]))
        obtain ⟨T, hT⟩ := valuationBound_9 submoduleInProof_54 pMemIdeal f₀ (fun a => Algebra.adjoin_induction (s := range y) (p := fun a _ => algebraMap E L a ∈ O) (fun _ ⟨i, e⟩ => e ▸ hAlgebraMapEqRingHom i)
          (fun c => IsScalarTower.algebraMap_apply k E L c ▸ valueEqZero_48 c) (fun _ _ _ _ a b => map_add (algebraMap E L) _ _ ▸ add_mem a b)
          (fun _ _ _ _ a b => map_mul (algebraMap E L) _ _ ▸ mul_mem a b) (hr.gen.le a.2)) (int O valueEqZero_48 hAlgebraMapEqRingHom) t0 s
        simp only [← v2] at hT
        refine ⟨T, ?_⟩
        rw [(matrixZModEqEval_2 P₁ β j z _ s).trans (congrArg (_ * · * _) (matrixZModEqProd P₁ β j z _ κ μ _)), matrixZModEqProd P₁ β j z _ κ μ T]
        have mulIdentity_5 := fun T : Fin r → Fin (n + 1) → Fin N => (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
          detLeVecCons cr _ _ _ (valuationLtOne i).1.1 (valuationLtOne i).1.2 (valuationLtOne i).2 _ (fun a b => aevalNeElim (fun a => D (.inr (i, a))) _ (fun a => kill _) _ (h1 _) (on β h0 i (ι i b)) a) (T i))).trans Finset.prod_mul_distrib
        rw [detEqFromCols _ fun u v w => by rw [v2, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, Derivation.leibniz_div, pMemIdeal.detEqFromCols u _ _ w, pMemIdeal.detEqFromCols u _ _ w, smul_zero, smul_zero, sub_zero, smul_zero],
          Finset.prod_congr rfl fun i _ => ((linearIndependentGtSubmodule (fun a => D (.inr (i, a))) _ ((p1 L _ β z i v1).trans_ne one_ne_zero) (S β i)).trans (by
            simp only [p1 L _ β z i v1, one_pow, one_mul, div_one])).symm] at v3
        have k1Impl := mulIdentity_5 fun i => Fin.cons (l β i) (S β i)
        have valueNeZero_2 := left_ne_zero_of_mul (k1Impl ▸ mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero (n + 1) (valuationLtOne i).2) (right_ne_zero_of_mul (v3 ▸ hg.ne)))
        refine le_of_mul_le_mul_left ?_ ((O.valuation.pos_iff).2 valueNeZero_2)
        rw [← map_mul, ← map_mul, ← mulIdentity_5 T, ← mul_assoc, mul_left_comm, ← k1Impl, mul_left_comm, v3, mul_assoc, map_mul, map_mul O.valuation (∏ i, _ ^ (n + 1))]
        exact mul_le_mul' le_rfl hT
    refine ⟨B, c, fun φ w R g finsuppStrictBound R1Impl hR _ => (hB (matrixZMod P₁ β φ w) R (ker β φ w g finsuppStrictBound) R1Impl fun i => (congrArg norm (RingHom.congr_fun (matrixZModIdentity P₁ β φ w) (y₁ i))).trans_le (hR i)).imp fun T h => ?_⟩
    rwa [(matrixZModEqEval_2 P₁ β φ w _ s).trans (congrArg (_ * · * _) (matrixZModEqProd P₁ β φ w _ κ μ _)), matrixZModEqProd P₁ β φ w _ κ μ T] at h
  choose B c hB using one
  obtain ⟨B', c', hu⟩ := valuationIdentity_2 B c
  refine ⟨B', c', fun φ R R1Impl hR w g β finsuppStrictBound v hvImpl => ?_⟩
  have z0 : ∀ i a, eval₂ (φ : A →+* ℂ) (P₁.mvPolynomialEqAeval (φ : A →+* ℂ) β w i) (G₁ a) = 0 := fun i a =>
    (matrixZModEqEval P₁ β φ w i _).symm.trans (ker β φ w g finsuppStrictBound _ ((matrixZModEqEval P₁ β j z i _).trans (on β (fun u => finsuppStrictBound (by rw [u, eval₂_zero])) i a)))
  have n0 : ∀ i, P₁.mvPolynomialEqAeval (φ : A →+* ℂ) β w i ≠ 0 := fun i u => one_ne_zero ((p1 ℂ _ β w i finsuppStrictBound).symm.trans (congrFun u _))
  choose S₀ ι κ _ u cp using fun i => submoduleInProof_54 N n 0 0 e₁ d A ℂ J (φ : A →+* ℂ) G₁ γ (l β i) _ h1 can (p1 ℂ _ β w i finsuppStrictBound) (z0 i)
  have le : Fin r → n + 1 ≤ N := fun i => by
    obtain ⟨b, -, li, -⟩ := can.2 ℂ (φ : A →+* ℂ) _ (n0 i) (Ideal.span_le.2 (range_subset_iff.2 (z0 i)) : gen G₁ ≤ RingHom.ker (eval₂Hom _ _))
    simpa using li.fintype_card_le_finrank
  choose s hs using fun i => @Finite.exists_max _ _ _ ⟨l β i⟩ _ fun a => ‖P₁.mvPolynomialEqAeval (φ : A →+* ℂ) β w i a‖
  obtain ⟨T, h⟩ := hB ⟨β, fun i => Fin.cons (l β i) (S₀ i), ι, κ, s⟩ φ w R g finsuppStrictBound R1Impl hR fun i => ⟨inj (le i) (cp i), (u i).ne_zero⟩
  have mulIdentity_5 := fun T : Fin r → Fin (n + 1) → Fin N => (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
    detLeVecCons cr _ _ (G₁ ∘ ι i) (inj (le i) (cp i)).1 (inj (le i) (cp i)).2 (u i).ne_zero (v i) (fun a b => (hvImpl i).1 a _ (Ideal.subset_span ⟨_, rfl⟩)) (T i))).trans Finset.prod_mul_distrib
  refine fin (t := ∏ i, ‖P₁.mvPolynomialEqAeval (φ : A →+* ℂ) β w i‖ ^ (n + 1)) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (u i).ne_zero) (mulIdentity_5 fun i => Fin.cons (l β i) (S β i)) (mulIdentity_5 T)
    ((norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hvImpl i).2 (T i))) (Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (n0 i)) _) (hu R R1Impl).1
    (le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_mul _ _).symm) (h.trans (mul_le_mul_of_nonneg_right ((hu R R1Impl).2 _) (norm_nonneg _))))
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (hs i)) _).trans_eq (norm_pow _ _).symm

end ProjectiveVarieties.B.AlgebraicNumbersProjCondition_2
