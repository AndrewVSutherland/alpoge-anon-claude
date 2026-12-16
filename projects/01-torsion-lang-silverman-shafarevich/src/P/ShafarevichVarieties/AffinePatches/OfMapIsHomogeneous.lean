import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.AlternantForms.ScalarColumnImage
import P.ShafarevichVarieties.JacobianCriterion.SkolemAll
import P.ShafarevichVarieties.AlternantForms.PowerSeriesFieldIdentity

set_option autoImplicit false
noncomputable section
open MvPolynomial hiding funext
namespace ProjectiveVarieties.DeriveCompLinearMapTheory
section
variable {N : ℕ} {A k : Type} [CommRing A] [Field k] (φ : A →+* k) (x w : Fin N → k)

def natDegreeBound (f : AddSubmonoidSubmoduleCarrier N A) : k := ∑ i, eval₂ φ x (pderiv i f) * w i
theorem matrixNegRight (f g : AddSubmonoidSubmoduleCarrier N A) : natDegreeBound φ x w (f + g) = natDegreeBound φ x w f + natDegreeBound φ x w g := by
  simp only [natDegreeBound, map_add, eval₂_add, add_mul, Finset.sum_add_distrib]
theorem sumIdentity_293 {ι : Type} (s : Finset ι) (f : ι → AddSubmonoidSubmoduleCarrier N A) : natDegreeBound φ x w (∑ i ∈ s, f i) = ∑ i ∈ s, natDegreeBound φ x w (f i) := by
  simp only [natDegreeBound, map_sum, eval₂_sum, Finset.sum_mul]
  exact Finset.sum_comm
theorem mulEqEval (f g : AddSubmonoidSubmoduleCarrier N A) : natDegreeBound φ x w (f * g) = eval₂ φ x f * natDegreeBound φ x w g + eval₂ φ x g * natDegreeBound φ x w f := by
  simp only [natDegreeBound, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem polynomialEqZero (b : Fin N) : natDegreeBound φ x w (X b) = w b := by simp [natDegreeBound, pderiv_X, Pi.single_apply, apply_ite (eval₂ φ x)]
theorem subEqEval_2 (c : k) {f : AddSubmonoidSubmoduleCarrier N A} {d : ℕ} (h : f.IsHomogeneous d) : natDegreeBound φ x (w - c • x) f = natDegreeBound φ x w f - c * (d * eval₂ φ x f) := by
  have e : natDegreeBound φ x x f = d * eval₂ φ x f := by simpa [natDegreeBound, mul_comm] using congrArg (eval₂Hom φ x) h.sum_X_mul_pderiv
  rw [← e]
  simp only [natDegreeBound, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm c]
theorem derivativeIdentity_4 {B : Type} [CommRing B] (ψ : B →+* A) (f : AddSubmonoidSubmoduleCarrier N B) : natDegreeBound φ x w (map ψ f) = natDegreeBound (φ.comp ψ) x w f := by
  simp only [natDegreeBound, pderiv_map, eval₂_map]
theorem evalIdentity_188 (cr : MatrixMvPolynomialCondition_2) {c : ℕ} (G : Fin c → AddSubmonoidSubmoduleCarrier N A) (κ : Fin c → Fin N) (j : Fin N) (f : AddSubmonoidSubmoduleCarrier N A) :
    natDegreeBound φ x (fun i => eval₂ φ x (detEqUpdate G κ j (X i))) f = eval₂ φ x (detEqUpdate G κ j f) := by
  rw [(cr N _ A G κ j).1 f, eval₂_sum]
  simp only [natDegreeBound, eval₂_mul]
theorem detIsHomogeneous {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (AddSubmonoidSubmoduleCarrier N A)} {t : ℕ} (h : ∀ a b, (M a b).IsHomogeneous t) :
    M.det.IsHomogeneous (Fintype.card ι * t) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun s _ => zsmul_mem (K := homogeneousSubmodule (Fin N) A _) ?_ _
  simpa using IsHomogeneous.prod Finset.univ (fun i => M (s i) i) (fun _ => t) fun i _ => h _ _
theorem matrixIdentity_5 {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {c c' : k} {M M' : ι → Fin N → k} {V : J → Fin N → k}
    (h : ∀ μ : ι → J, c' * (Matrix.of fun a b => ∑ m, M' b m * V (μ a) m).det = c * (Matrix.of fun a b => ∑ m, M b m * V (μ a) m).det)
    {w : ι → Fin N → k} (hw : ∀ a, w a ∈ Submodule.span k (Set.range V)) :
    c' * (Matrix.of fun a b => ∑ m, M' b m * w a m).det = c * (Matrix.of fun a b => ∑ m, M b m * w a m).det := by
  choose t ht using fun a => (Submodule.mem_span_range_iff_exists_fun k).1 (hw a)
  obtain rfl : (fun a => ∑ j, t a j • V j) = w := funext ht
  have e : ∀ M : ι → Fin N → k, (Matrix.of fun a b => ∑ m, M b m * (∑ j, t a j • V j) m).det =
      ∑ μ : ι → J, (∏ a, t a (μ a)) • (Matrix.of fun a b => ∑ m, M b m * V (μ a) m).det := fun M =>
    let F := (Matrix.detRowAlternating (R := k) (n := ι)).toMultilinearMap.compLinearMap fun _ => (Matrix.of M).mulVecLin
    (F.map_sum fun a j => t a j • V j).trans (Finset.sum_congr rfl fun μ _ => F.map_smul_univ (fun a => t a (μ a)) fun a => V (μ a))
  rw [e, e, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [mul_smul_comm, mul_smul_comm, h]
end

section
variable {σ : DepTauCardDepData} {A k J J' : Type} [CommRing A] [Field k] (P : GenData σ A) (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k)
theorem evalIdentity_11 (w : Fin σ.r × Fin σ.n → Fin σ.N' → k) : P.natDegreeIdentity φ β x w = eval₂ φ x (P.u β) / eval₂ φ x (P.h β) *
    (Matrix.of fun a b : Fin σ.r × Fin σ.n => (eval₂ φ x (P.h β) ^ 2)⁻¹ * (eval₂ φ x (P.h β) * natDegreeBound φ x (w a) (P.ψ β b.1 (σ.S β b.1 b.2)) -
      eval₂ φ x (P.ψ β b.1 (σ.S β b.1 b.2)) * natDegreeBound φ x (w a) (P.h β))).det := by
  refine congrArg (fun M : Matrix _ _ k => _ * M.det) (Matrix.ext fun a b => ?_)
  simp only [Matrix.of_apply, natDegreeBound, eval₂_sub, eval₂_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem ringHomIdentity_2 {B : Type} [CommRing B] (Q : GenData σ B) (ψ : B →+* A) : (Q.toAffinePoint ψ).mvPolynomialEqAeval φ β x = Q.mvPolynomialEqAeval (φ.comp ψ) β x := by
  funext i j
  simp only [GenData.mvPolynomialEqAeval, GenData.toAffinePoint, eval₂_map]
theorem ringHomIdentity {B : Type} [CommRing B] (Q : GenData σ B) (ψ : B →+* A) (w) : (Q.toAffinePoint ψ).natDegreeIdentity φ β x w = Q.natDegreeIdentity (φ.comp ψ) β x w := by
  simp only [evalIdentity_11, GenData.toAffinePoint, eval₂_map, derivativeIdentity_4]
variable {c : ℕ} (G : Fin c → AddSubmonoidSubmoduleCarrier σ.N' A) (κ : Fin c → Fin σ.N') (μ : Fin σ.r × Fin σ.n → Fin σ.N')
def ackBound : AddSubmonoidSubmoduleCarrier σ.N' A := P.u β * (Matrix.of fun a b : Fin σ.r × Fin σ.n => P.h β * detEqUpdate G κ (μ a) (P.ψ β b.1 (σ.S β b.1 b.2)) -
  P.ψ β b.1 (σ.S β b.1 b.2) * detEqUpdate G κ (μ a) (P.h β)).det
theorem evalIdentity_262 (cr : MatrixMvPolynomialCondition_2) : (P.natDegreeIdentity φ β x fun a i => eval₂ φ x (detEqUpdate G κ (μ a) (X i))) =
    eval₂ φ x (ackBound P β G κ μ) / eval₂ φ x (P.h β ^ (1 + 2 * Fintype.card (Fin σ.r × Fin σ.n))) := by
  have e : ∀ (M : Matrix (Fin σ.r × Fin σ.n) _ (AddSubmonoidSubmoduleCarrier σ.N' A)) (t : k), (t • M.map (eval₂ φ x)).det = t ^ Fintype.card (Fin σ.r × Fin σ.n) * eval₂ φ x M.det :=
    fun M t => (Matrix.det_smul _ _).trans (congrArg _ (RingHom.map_det (eval₂Hom φ x) M).symm)
  rw [evalIdentity_11, ackBound, eval₂_mul, eval₂_pow, pow_add, pow_mul, pow_one, ← div_mul_div_comm, div_eq_inv_mul (eval₂ φ x (Matrix.det _)), ← inv_pow (_ ^ 2), ← e]
  refine congrArg (fun M : Matrix _ _ k => _ * M.det) (Matrix.ext fun a b => ?_)
  simp only [evalIdentity_188 φ x cr, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, eval₂_sub, eval₂_mul, smul_eq_mul, inv_pow]
theorem ackBoundIsHomogeneous_2 (cr : MatrixMvPolynomialCondition_2) {d : ℕ} (hG : ∀ i, (G i).IsHomogeneous d) (h : (P.h β).IsHomogeneous σ.e) (u : (P.u β).IsHomogeneous σ.e)
    (s : ∀ i j, (P.ψ β i j).IsHomogeneous σ.e) :
    (ackBound P β G κ μ).IsHomogeneous (σ.e + Fintype.card (Fin σ.r × Fin σ.n) * (σ.e + (σ.e - 1 + c * (d - 1)))) := by
  have e : ∀ j {f : AddSubmonoidSubmoduleCarrier σ.N' A}, f.IsHomogeneous σ.e → (detEqUpdate G κ j f).IsHomogeneous (σ.e - 1 + c * (d - 1)) := fun j f t => by
    rw [(cr _ _ A G κ j).1 f]
    exact IsHomogeneous.sum _ _ _ fun i _ => t.pderiv.mul ((cr _ _ A G κ j).2.2.2.1 d hG i)
  exact u.mul (detIsHomogeneous fun a b => (h.mul (e _ (s _ _))).sub ((s _ _).mul (e _ h)))

theorem sMemEval (o : CramerGeneratesSolutionsGlobalData) [Fintype J] [Fintype J'] {G : J → AddSubmonoidSubmoduleCarrier σ.N A} {G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A} {y : Fin σ.r → Fin σ.N → k} {d : ℕ}
    (evalEqZero_3 : IsHomogeneousGenCondition (σ.r * σ.n) σ.d' 0 0 G') (hG : ∀ j, (G j).IsHomogeneous d) (hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
      ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e)
    (evalEqFderiv : ∀ (K : Type) [Field K] (ψ : A →+* K) z, subringInProof_3 (gen G') ψ z → ∃ β, eval₂ ψ z (P.h β) ≠ 0) (on : subringInProof_3 (gen G') φ x)
    (V : ∀ (f : AddSubmonoidSubmoduleCarrier σ.N' A) t, f.IsHomogeneous t → eval₂ φ x f = 0 → ∀ (K : Type) [Field K] (ψ : A →+* K) z, subringInProof_3 (gen G') ψ z → eval₂ ψ z f = 0)
    (val : ∀ β, eval₂ φ x (P.h β) ≠ 0 ∧ ∀ i, P.mvPolynomialEqAeval φ β x i = (y i (σ.l β i))⁻¹ • y i) (hy : ∀ i j, eval₂ φ (y i) (G j) = 0)
    (subInProof_11 : ∀ w : Fin σ.r × Fin σ.n → _, (∀ a j, natDegreeBound φ x (w a) (G' j) = 0) → ∃ t, ∀ β, P.natDegreeIdentity φ β x w = t) : IsHomogeneousPtsSubringGenData G G' P := by
  have cr := o.cramer
  have one : ∀ {K : Type} [Field K] (ψ : A →+* K) z β i, eval₂ ψ z (P.h β) ≠ 0 → P.mvPolynomialEqAeval ψ β z i (σ.l β i) = 1 := fun ψ z β i h => by
    rw [GenData.mvPolynomialEqAeval, ((hom β).2.2 i).1, div_self h]
  have ev : ∀ {K : Type} [Field K] (ψ : A →+* K) z β i j, eval₂ ψ z (P.h β) ≠ 0 →
      eval₂ ψ z (aeval (P.ψ β i) (G j)) = eval₂ ψ z (P.h β) ^ d * eval₂ ψ (P.mvPolynomialEqAeval ψ β z i) (G j) := fun ψ z β i j h => by
    rw [← powerSeries.submoduleMemSubring ψ _ _ (hG j)]
    refine (eval₂Hom_bind₁ ψ z (P.ψ β i) (G j)).trans (congrArg (eval₂ ψ · (G j)) (funext fun t => ?_))
    exact (mul_div_cancel₀ _ h).symm
  refine ⟨hom, fun K _ ψ z aevalMembership => ⟨evalEqFderiv K ψ z aevalMembership, fun β h => ⟨fun i => ((o.gen _ A J G).1 K ψ _).1.2
    ⟨fun e => one_ne_zero ((one ψ z β i h).symm.trans (congrFun e _)), fun j => ?_⟩, fun β' h' => ⟨fun i => ⟨P.mvPolynomialEqAeval ψ β' z i (σ.l β i), funext fun j => ?_⟩,
      fun w hw => ?_⟩⟩⟩⟩
  · refine (mul_eq_zero.1 ((ev ψ z β i j h).symm.trans (V _ _ ((hG j).aeval _ ((hom β).2.2 i).2) ?_ K ψ z aevalMembership))).resolve_left (pow_ne_zero _ h)
    rw [ev φ x β i j (val β).1, (val β).2, powerSeries.submoduleMemSubring φ _ _ (hG j), hy, mul_zero, mul_zero]
  · have e : ∀ {K : Type} [Field K] (ψ : A →+* K) z, eval₂ ψ z (P.h β) ≠ 0 → eval₂ ψ z (P.h β') ≠ 0 →
        (eval₂ ψ z (P.ψ β' i j * P.h β - P.ψ β' i (σ.l β i) * P.ψ β i j) = 0 ↔ P.mvPolynomialEqAeval ψ β' z i j = P.mvPolynomialEqAeval ψ β' z i (σ.l β i) * P.mvPolynomialEqAeval ψ β z i j) :=
      fun ψ z a b => by
        rw [eval₂_sub, eval₂_mul, eval₂_mul, sub_eq_zero, GenData.mvPolynomialEqAeval, GenData.mvPolynomialEqAeval, GenData.mvPolynomialEqAeval, div_mul_eq_mul_div, div_left_inj' b, ← mul_div_assoc,
          eq_div_iff a]
    refine (e ψ z h h').1 (V _ _ (((((hom β').2.2 i).2 j).mul (hom β).1).sub ((((hom β').2.2 i).2 _).mul (((hom β).2.2 i).2 j)))
      ((e φ x (val β).1 (val β').1).2 ?_) K ψ z aevalMembership)
    have t := one φ x β i (val β).1
    simp only [(val _).2, Pi.smul_apply, smul_eq_mul] at t ⊢
    linear_combination -((y i (σ.l β' i))⁻¹ * y i j) * t
  · obtain ⟨ι, κ, g, -, h4⟩ := evalEqZero_3.2.1 K ψ z aevalMembership
    rw [eval₂_mul, mul_ne_zero_iff] at h4
    obtain ⟨μ₀, -, h9Impl, -⟩ := hInlGt.fieldIdentity (Matrix.of fun r s => eval₂ ψ z (pderiv s (G' (ι r)))) κ
      (fun h0 => h4.2 ((RingHom.map_det (eval₂Hom ψ z) _).trans h0)) rfl (fun j s => eval₂ ψ z (detEqUpdate (G' ∘ ι) κ j (X s))) _ h4.2
      (fun j => funext fun r => (evalIdentity_188 ψ z cr (G' ∘ ι) κ j (G' (ι r))).trans
        ((congrArg (eval₂ ψ z) ((cr _ _ A (G' ∘ ι) κ j).2.1 r)).trans (eval₂_zero _ _)))
      fun j i hi => by
        rw [(cr _ _ A (G' ∘ ι) κ j).2.2.1 i hi]
        split_ifs
        exacts [rfl, eval₂_zero _ _]
    refine matrixIdentity_5 (fun μ => ?_) fun a => (h9Impl (w a)).2 (funext fun r => hw a _ (Ideal.subset_span ⟨ι r, rfl⟩))
    obtain ⟨_, _, can⟩ := evalEqZero_3.2.2
    obtain ⟨v, _, v1, v2, -⟩ := can.2 k φ x on.1 on.2
    obtain ⟨t, ht⟩ := subInProof_11 (fun a i => eval₂ φ x (detEqUpdate (G' ∘ ι) κ ((μ₀ ∘ μ) a) (X i))) fun a j => (evalIdentity_188 φ x cr _ κ _ _).trans
      (Eq.trans (congrArg (eval₂ φ x) (congrArg Matrix.det (Matrix.ext fun r q => by cases r using Fin.cases <;> rfl)))
        (((((o.gen _ A J' G').1 k φ x).2 on).2 _ v ⟨v1, v2⟩).2.2 (Fin.cons j ι) (Fin.cons (μ₀ (μ a)) κ)))
    have e := (ht β').trans (ht β).symm
    have closedBallMembership := fun β => ackBoundIsHomogeneous_2 P β (G' ∘ ι) κ (μ₀ ∘ μ) cr (fun i => evalEqZero_3.1 _) (hom β).1 (hom β).2.1 fun i => ((hom β).2.2 i).2
    refine (evalIdentity_262 P ψ β' z (G' ∘ ι) κ (μ₀ ∘ μ) cr).trans (Eq.trans ?_ (evalIdentity_262 P ψ β z (G' ∘ ι) κ (μ₀ ∘ μ) cr).symm)
    rw [evalIdentity_262 P φ β' x _ _ _ cr, evalIdentity_262 P φ β x _ _ _ cr, div_eq_div_iff (by rw [eval₂_pow]; exact pow_ne_zero _ (val β').1)
      (by rw [eval₂_pow]; exact pow_ne_zero _ (val β).1), ← eval₂_mul, ← eval₂_mul, ← sub_eq_zero, ← eval₂_sub] at e
    rw [div_eq_div_iff (by rw [eval₂_pow]; exact pow_ne_zero _ h') (by rw [eval₂_pow]; exact pow_ne_zero _ h), ← eval₂_mul, ← eval₂_mul,
      ← sub_eq_zero, ← eval₂_sub]
    exact V _ _ (((closedBallMembership β').mul ((hom β).1.pow _)).sub ((closedBallMembership β).mul ((hom β').1.pow _))) e K ψ z aevalMembership
end

variable {N : ℕ} {k E L J : Type} [Field k] [Field E] [Field L] [Algebra E L] {G : J → AddSubmonoidSubmoduleCarrier N E} {z w : Fin N → L}
theorem differentialEqAevalAeval (D : Derivation E L L) (h : ∀ i, D (z i) = w i) (f : AddSubmonoidSubmoduleCarrier N E) : D (eval₂ (algebraMap E L) z f) = natDegreeBound (algebraMap E L) z w f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [natDegreeBound]
  | add p q a b => rw [eval₂_add, map_add, matrixNegRight, a, b]
  | mul_X p i a => rw [eval₂_mul, mulEqEval, polynomialEqZero, D.leibniz, a, eval₂_X, h, smul_eq_mul, smul_eq_mul]
theorem subringGen (o : CramerGeneratesSolutionsGlobalData) [Fintype J] {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (g : FilterCondition G z) : subringInProof_3 (gen G) (algebraMap E L) z :=
  ((o.gen N E J G).1 L _ z).1.2 ⟨g.1, fun j => (g.2 _ d (hG j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩⟩
theorem aevalEqPolynomial (o : CramerGeneratesSolutionsGlobalData) [Fintype J] {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (g : FilterCondition G z) {b : Fin N} (subringInProof_19 : z b = 1) (wbImpl : w b = 0)
    (top : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤) (hw : ∀ j, natDegreeBound (algebraMap E L) z w (G j) = 0) :
    ∃ D : Derivation E L L, ∀ i, D (z i) = w i := by
  have on := subringGen o hG g
  refine o.derive N E L z w (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))) fun f hf => ?_
  · rintro _ ⟨i, j, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  have finrankEqSubmodule : ∀ (m : ℕ) (u : AddSubmonoidSubmoduleCarrier N E), natDegreeBound (algebraMap E L) z w (X b ^ m * u) = natDegreeBound (algebraMap E L) z w u := fun m u => by
    induction m with
    | zero => rw [pow_zero, one_mul]
    | succ m ih => rw [pow_succ', mul_assoc, mulEqEval, polynomialEqZero, eval₂_X, subringInProof_19, wbImpl, ih, one_mul, mul_zero, add_zero]
  have s := (g.2 (∑ m ∈ Finset.range (f.totalDegree + 1), X b ^ (f.totalDegree - m) * homogeneousComponent m f) f.totalDegree
    (IsHomogeneous.sum _ _ _ fun m hm => by
      have := (isHomogeneous_X_pow b (f.totalDegree - m)).mul (homogeneousComponent_isHomogeneous m f)
      rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))] at this)).2 (by
    simp only [map_sum, map_mul, map_pow, aeval_X, subringInProof_19, one_pow, one_mul]
    rw [← map_sum, sum_homogeneousComponent, hf])
  have t : natDegreeBound (algebraMap E L) z w _ = 0 := (((o.sat N E (gen G)).2.2.2.1 L _ z).2 on).ge (((((o.gen N E J G).1 L _ z).2 on).1 w).2 hw) _ s
  rw [sumIdentity_293] at t
  simp only [finrankEqSubmodule] at t
  rwa [← sumIdentity_293, sum_homogeneousComponent] at t
theorem exp (o : CramerGeneratesSolutionsGlobalData) [CharZero E] {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → L} (powBoundCastInjective : IsTranscendenceBasis E x) (D : ι → Derivation E L L)
    (du : ∀ u v, D u (x v) = if u = v then 1 else 0) (D' : Derivation E L L) (y : L) : D' y = ∑ q, D' (x q) * D q y := by
  have s : ∀ y, (∑ q, D' (x q) • D q) y = ∑ q, D' (x q) * D q y := fun y =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun q => D' (x q) • D q) Finset.univ) y).trans (Finset.sum_apply _ _ _)
  have := ((o.smoothHypersurfaces E L).1 (Set.range x) y).1 (powBoundCastInjective.isAlgebraic_field.isAlgebraic y) (D' - ∑ q, D' (x q) • D q) (by
    rintro _ ⟨v, rfl⟩
    rw [Derivation.sub_apply, s]
    simp [du])
  rwa [Derivation.sub_apply, s, sub_eq_zero] at this
variable [Algebra k L]
def up (D : Derivation k L L) (h : ∀ c : E, D (algebraMap E L c) = 0) : Derivation E L L :=
  .mk' { toFun := D, map_add' := map_add D
         map_smul' := fun c y => by rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, RingHom.id_apply, Algebra.smul_def c, smul_eq_mul] } D.leibniz

variable {σ : DepTauCardDepData} {a p b : ℕ} {G' : J → AddSubmonoidSubmoduleCarrier σ.N' E} {P : GenData σ E} {γ : singleIdentityLeD σ.N σ.n a E} {l : Fin σ.N} {S : Fin σ.n → Fin σ.N}
  {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L} (h : DerivationPropsData b G' P γ l S x D ω z)
include h
theorem norm : ∃ z c, z c = 1 ∧ DerivationPropsData b G' P γ l S x D ω z := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h.specIdentity.1
  have c0 : (z c)⁻¹ ≠ 0 := inv_ne_zero hc
  have sc : ∀ {f : AddSubmonoidSubmoduleCarrier σ.N' E} {d}, f.IsHomogeneous d → aeval ((z c)⁻¹ • z) f = (z c)⁻¹ ^ d * aeval z f := powerSeries.submoduleMemSubring (algebraMap E L) _ z
  have q : ∀ {f : AddSubmonoidSubmoduleCarrier σ.N' E} β, f.IsHomogeneous σ.e → aeval ((z c)⁻¹ • z) f / aeval ((z c)⁻¹ • z) (P.h β) = aeval z f / aeval z (P.h β) := fun β t => by
    rw [sc t, sc (h.hom β).1, mul_div_mul_left _ _ (pow_ne_zero _ c0)]
  refine ⟨(z c)⁻¹ • z, c, inv_mul_cancel₀ hc, h.evalEqZero_3, ⟨smul_ne_zero c0 h.specIdentity.1, fun f d t => ?_⟩, ?_, h.pos, h.hom, h.cover, fun β => ?_⟩
  · rw [sc t, mul_eq_zero_iff_left (pow_ne_zero _ c0)]
    exact h.specIdentity.2 f d t
  · simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c0]
    exact h.top
  · rw [show P.mvPolynomialEqAeval (algebraMap E L) β ((z c)⁻¹ • z) = P.mvPolynomialEqAeval (algebraMap E L) β z from funext fun i => funext fun j => q β (((h.hom β).2.2 i).2 j),
      q β (h.hom β).2.1, sc (h.hom β).1]
    exact ⟨mul_ne_zero (pow_ne_zero _ c0) (h.val β).1, (h.val β).2⟩
theorem algebraMapEqT_3 (o : CramerGeneratesSolutionsGlobalData) [CharZero E] [Fintype J] {c : Fin σ.N'} (zc : z c = 1) (powBoundCastInjective : IsTranscendenceBasis E fun q : Fin σ.r × Fin σ.n => x q.1 (S q.2))
    (kill : ∀ u e, D (.inr u) (algebraMap E L e) = 0) (du : ∀ u v : Fin σ.r × Fin σ.n, D (.inr u) (x v.1 (S v.2)) = if u = v then 1 else 0)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → L) (hw : ∀ a j, natDegreeBound (algebraMap E L) z (w a) (G' j) = 0) :
    ∃ t, ∀ β, P.natDegreeIdentity (algebraMap E L) β z w = t := by
  choose D' hD using fun u => aevalEqPolynomial (w := w u - w u c • z) o h.evalEqZero_3.1 h.specIdentity zc (by simp [zc]) h.top fun j => by
    rw [subEqEval_2 _ _ _ _ (h.evalEqZero_3.1 j), hw, (subringGen o h.evalEqZero_3.1 h.specIdentity).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero, mul_zero, sub_zero]
  refine ⟨ω * (Matrix.of fun u v : Fin σ.r × Fin σ.n => D' u (x v.1 (S v.2))).det, fun β => ?_⟩
  rw [← (h.val β).2.2.1, mul_assoc, mul_comm (Matrix.det _), ← Matrix.det_mul, evalIdentity_11]
  refine congrArg (fun M : Matrix _ _ L => _ * M.det) (Matrix.ext fun u v => Eq.trans ?_ (exp o powBoundCastInjective (fun u => up (D (.inr u)) (kill u)) du (D' u) _))
  rw [GenData.mvPolynomialEqAeval, Derivation.leibniz_div, differentialEqAevalAeval _ (hD u), differentialEqAevalAeval _ (hD u), subEqEval_2 _ _ _ _ (h.hom β).1, subEqEval_2 _ _ _ _ (((h.hom β).2.2 _).2 _)]
  simp only [Matrix.of_apply, smul_eq_mul]
  ring
end ProjectiveVarieties.DeriveCompLinearMapTheory

namespace ProjectiveVarieties
open DeriveCompLinearMapTheory in
theorem mvPolynomialClearMap : CramerGeneratesSolutionsGlobalData → CardFilterCardCondition → ProjectiveVarietiesCondition_37 := by
  intro o va k E L J _ _ _ _ _ _ _ _ _ N n d a b e r m p κ τ δ y A₀ G G₀ γ γ₀ l₀ S₀ x D ω _ hb _ e1 _ hG _ mvPolynomialInProof_4 N' d' q e' q' l S G' P z hp
  clear e1
  have := RingHom.charZero (algebraMap k ℂ)
  have := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨z, c, zc, hp⟩ := DeriveCompLinearMapTheory.norm hp
  have subInProof_11 := algebraMapEqT_3 hp o zc mvPolynomialInProof_4.basis (fun u t => by
    rw [((o.smoothHypersurfaces k L).2.2 E).2 p τ δ hb.basis hb.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((mvPolynomialInProof_4.dual (.inr u) (.inl i)).trans (if_neg Sum.inr_ne_inl)))
    fun u v => (mvPolynomialInProof_4.dual (.inr u) (.inr v)).trans (if_congr Sum.inr_injective.eq_iff rfl rfl)
  obtain ⟨T₁, f₁, h₁⟩ := o.hMap_13 _ _ _ _ _ E _ G' hp.evalEqZero_3
  obtain ⟨T₂, f₂, h₂⟩ := hPowEqLtOfLtOfLe.nz (fun J _ F f h => (o.sat N' E (gen F)).2.2.2.2.1 f fun k _ φ x t => h k φ x (((o.gen _ E J F).1 k φ x).1.1 t))
    (F₀ := G') (H₀ := P.h) fun K _ φ w t => hp.cover K φ w (((o.gen _ E _ G').1 K φ w).1.2 t)
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A τ₁ y₁ G₁ hScIdentity P₁ _ sub _ _ g1 g2 continuousLinearMapInProof => ?_⟩
  have i : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have s : T₁ ∪ T₂ ⊆ Set.range (A.val : A →+* E) := fun t m => ⟨⟨t, sub m⟩, rfl⟩
  generalize (A.val : A →+* E) = ι at i s g1 g2 continuousLinearMapInProof
  have evalEqZero_3 := h₁ A ι hScIdentity i (Set.subset_union_left.trans s) g2
  subst g1 g2 continuousLinearMapInProof
  have on := subringGen o hp.evalEqZero_3.1 hp.specIdentity
  refine ⟨evalEqZero_3, sMemEval P₁ ((algebraMap E L).comp ι) z o (y := x) evalEqZero_3 (fun j => .of_map i (hG j)) (fun β => ⟨.of_map i (hp.hom β).1, .of_map i (hp.hom β).2.1,
    fun t => ⟨map_injective ι i ((hp.hom β).2.2 t).1, fun j => .of_map i (((hp.hom β).2.2 t).2 j)⟩⟩)
    (fun K _ ψ w t => h₂ A ι i (Set.subset_union_right.trans s) hScIdentity P₁.h (fun _ => rfl) (fun _ => rfl) K ψ w (((o.gen _ A _ hScIdentity).1 K ψ w).1.1 t))
    (((o.gen _ A _ hScIdentity).1 L _ z).1.2 ⟨on.1, fun j => (eval₂_map ι z _ _).symm.trans (on.2 _ (Ideal.subset_span ⟨j, rfl⟩))⟩)
    (fun f t hf u => va _ _ A E _ ι hScIdentity f i evalEqZero_3.2.1 ((hp.specIdentity.2 _ t (hf.map ι)).2 ((eval₂_map ι z _ f).trans u)))
    (fun β => ⟨(eval₂_map ι z _ _).symm.trans_ne (hp.val β).1, fun t => (congrFun (ringHomIdentity_2 _ β z P₁ ι) t).symm.trans ((hp.val β).2.1 t)⟩)
    (fun t j => (eval₂_map ι _ _ _).symm.trans ((mvPolynomialInProof_4.on t).1.2 _ (Ideal.subset_span ⟨j, rfl⟩))) fun w hw => ?_⟩
  exact (subInProof_11 w fun u j => (derivativeIdentity_4 _ z _ ι _).trans (hw u j)).imp fun t ht β => (ringHomIdentity _ β z P₁ ι w).symm.trans (ht β)
end ProjectiveVarieties
