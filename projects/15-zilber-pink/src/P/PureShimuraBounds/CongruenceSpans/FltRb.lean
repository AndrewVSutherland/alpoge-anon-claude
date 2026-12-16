import P.PureShimuraBounds.CongruenceSpans.GeneralPosition
import P.PureShimuraBounds.CongruenceSpans.MatrixSuccCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.IntegralShimuraModels.MaximalSpecialFiniteness.ProveClosedDistanceConstraints

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.LtAckRightIdLeIterateOfIdLeTheory
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.constantZeroImpl PureShimura.SubmoduleEqvCondition MvPolynomial Set Function PureShimuraBounds.K AckLeAckLtAckRightTheory
open Algebra (adjoin subset_adjoin)
open Fintype (card)
open scoped Classical
section
variable {k E κ : Type} [Field k] [CommRing E] [Algebra k E] [Fintype κ] {O : Subring k} {b : ℕ} {z : κ → E}
omit [Fintype κ] in
theorem mvPolynomialEqT {P : MvPolynomial κ k} (h : ∀ a, P.coeff a ∈ O) : ∃ Q, map O.subtype Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun _ u => let ⟨a, _, e⟩ := mem_coeffs_iff.1 u; ⟨⟨_, h a⟩, e.symm⟩
theorem rangeEqTop (p : MvPolynomial κ k → Prop) : ∃ (ν : Type) (_ : Fintype ν) (g : ν → MvPolynomial κ k), card ν ≤ (b + 1) ^ card κ ∧
    (∀ l, matrixInProof_9 b (g l) ∧ p (g l)) ∧ Ideal.span {P | matrixInProof_9 b P ∧ p P} = Ideal.span (range g) := by
  obtain ⟨t, a, e, i⟩ := exists_linearIndependent k {P | matrixInProof_9 b P ∧ p P}
  have s : range (Subtype.val : t → _) ≤ Submodule.span k (range fun m : subringInProof_17 κ b => monomial (finsuppAntidiagIffDegree m) (1 : k)) := by
    rintro _ ⟨P, rfl⟩
    rw [← subringEqP (a P.2).1.1]
    exact Submodule.sum_mem _ fun m _ => by
      simpa [smul_monomial] using Submodule.smul_mem _ (P.1.coeff (finsuppAntidiagIffDegree m)) (Submodule.subset_span (R := k) (mem_range_self
        (f := fun m : subringInProof_17 κ b => monomial (finsuppAntidiagIffDegree m) (1 : k)) m))
  have := i.finite_of_le_span_finite _ _ s
  have := Fintype.ofFinite t
  refine ⟨t, this, _, ((linearIndependent_le_span_aux' _ i _ s).trans (Fintype.card_range_le _)).trans_eq (by simp), fun l => a l.2, ?_⟩
  rw [Subtype.range_coe]
  exact le_antisymm (Ideal.span_le.2 fun P u => Submodule.span_subset_span k _ t (e.ge (Submodule.subset_span u))) (Ideal.span_mono a)
variable (b O) in
structure SubringLamCondition : Prop where
  al : ∀ c, IsAlgebraicSubringCondition b c → c ∈ O
  flt : ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] (M : μ → ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
    (∀ i l, matrixInProof_9 b (map O.subtype (M i l))) → ∀ (x : ν → MvPolynomial σ k) (c : μ → MvPolynomial σ O),
      (∀ i, ∑ l, map O.subtype (M i l) * x l = map O.subtype (c i)) → ∃ y : ν → _, ∀ i, ∑ l, M i l * y l = c i
variable {ν : Type} [Fintype ν] {g : ν → MvPolynomial κ O} (o : SubringLamCondition O b) (n : card κ ≤ b) (p : ∀ l, matrixInProof_9 b (map O.subtype (g l)))
  (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l)))
include e
omit [Fintype κ] [Fintype ν] in
theorem g0Impl (l : ν) : aeval z (g l) = 0 := (aevalIdentity_41 O z _).symm.trans (e.ge (Ideal.subset_span ⟨l, rfl⟩))
include o n p
theorem SubringLamCondition.cardEqLinearMap (c : card ν ≤ b) {q : MvPolynomial κ O} (h : aeval z q = 0) : q ∈ Ideal.span (range g) := by
  obtain ⟨x, u⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e.le ((aevalIdentity_41 O z q).trans h))
  obtain ⟨y, v⟩ := o.flt κ Unit ν (fun _ => g) n c (fun _ => p) x (fun _ => q) fun _ => by simpa only [mul_comm] using u
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨y, by simpa only [mul_comm] using v ()⟩
theorem SubringLamCondition.natDegreeNeEval {μ ρ : Type} [Fintype μ] [Fintype ρ] (M : μ → ρ → MvPolynomial κ O) (c : card ρ + card μ * card ν ≤ b) (b0Impl : 1 ≤ b)
    (q : ∀ i l, matrixInProof_9 b (map O.subtype (M i l))) {x : ρ → E} (hx : ∀ l, x l ∈ adjoin k (range z))
    (h : ∀ i, ∑ l, aeval z (M i l) * x l ∈ adjoin O (range z)) :
    ∃ y : ρ → E, (∀ l, y l ∈ adjoin O (range z)) ∧ ∀ i, ∑ l, aeval z (M i l) * y l = ∑ l, aeval z (M i l) * x l := by
  choose x' u using fun l => adjoinIffMvPolynomial.1 (hx l)
  choose c' v using fun i => adjoinIffMvPolynomial.1 (h i)
  choose w t using fun i => Ideal.mem_span_range_iff_exists_fun.1 (e.le (show map O.subtype (c' i) - ∑ l, map O.subtype (M i l) * x' l ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_sum, map_mul, aevalIdentity_41, u, v, sub_self]))
  obtain ⟨y, s⟩ := o.flt κ μ (ρ ⊕ μ × ν) (fun i => Sum.elim (M i) fun j => if i = j.1 then g j.2 else 0) n (by simpa using c)
    (fun i => Sum.rec (q i) fun j => by
      rw [Sum.elim_inr]
      split_ifs
      exacts [p _, by rw [map_zero, ← C_0]; exact matrixMvPolynomial_4 (subringCard b0Impl)]) (Sum.elim x' fun j => w j.1 j.2) c' fun i => by
      rw [sub_eq_iff_eq_add'.1 (t i).symm, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i
        (fun j _ d => by simp [d.symm]) (by simp)]
      simp [mul_comm]
  refine ⟨fun l => aeval z (y (.inl l)), fun l => adjoinIffMvPolynomial.2 ⟨_, rfl⟩, fun i => ?_⟩
  rw [← v, ← s, Fintype.sum_sum_type, map_add, map_sum, map_sum, Finset.sum_eq_zero (s := Finset.univ (α := μ × ν)) fun j _ => by
    rw [Sum.elim_inr, map_mul]
    split_ifs <;> simp only [g0Impl e, map_zero, zero_mul], add_zero]
  simp only [map_mul, Sum.elim_inl]
end
section
variable {C E κ : Type} [CommRing C] [CommRing E] [Algebra C E] {z : κ → E} {A : Subring E} (h : ∀ f, f ∈ A ↔ f ∈ adjoin C (range z))
def matrixInProof_73 : C →+* A := (algebraMap C E).codRestrict A fun c => (h _).2 (Subalgebra.algebraMap_mem _ c)
def zzImpl (i : κ) : A := ⟨z i, (h _).2 (subset_adjoin ⟨i, rfl⟩)⟩
theorem aevalEqEval_4 {σ : Type} (y : σ → A) (q : MvPolynomial σ C) : (eval₂Hom (matrixInProof_73 h) y q).1 = aeval (fun i => (y i).1) q :=
  map_eval₂Hom (matrixInProof_73 h) y A.subtype q
theorem evalIffAeval_2 (q : MvPolynomial κ C) : (eval₂Hom (matrixInProof_73 h) (zzImpl h) q).1 = aeval z q := aevalEqEval_4 h _ q
theorem kroneckerMapEqTrace {q : MvPolynomial κ C} : eval₂Hom (matrixInProof_73 h) (zzImpl h) q = 0 ↔ aeval z q = 0 := Subtype.ext_iff.trans (evalIffAeval_2 h q ▸ Iff.rfl)
theorem subMembership_14 : Surjective (eval₂Hom (matrixInProof_73 h) (zzImpl h)) := fun f => (adjoinIffMvPolynomial.1 ((h _).1 f.2)).imp fun q u => Subtype.ext ((evalIffAeval_2 h q).trans u)
theorem evalIdentity_31 {σ : Type} {S : Subring E} (l : S ≤ A) (α : S →+* C) (u : ∀ c, algebraMap C E (α c) = c) (y : σ → A) :
    eval₂Hom (Subring.inclusion l) y = (eval₂Hom (matrixInProof_73 h) y).comp (map α) :=
  ringHom_ext (fun c => by simpa using Subtype.ext (u c).symm) fun i => by simp
end
theorem subringMembership {k E κ ν P : Type} [Field k] [CommRing E] [IsDomain E] [Algebra k E] [Fintype κ] [Fintype ν] [CommRing P] {O : Subring k}
    [ValuationRing O] {b R d : ℕ} {z : κ → E} {g : ν → MvPolynomial κ O} (o : SubringLamCondition O b) (n : card κ ≤ b) (r2 : 2 ≤ R) (normLeC : finrankEqSubmodule^[4] R ≤ b)
    (rb' : R ≤ b) (p : ∀ l, matrixInProof_9 R (map O.subtype (g l)))
    (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l))) (c : card ν + d + card κ * card ν ≤ b)
    {A A₀ : Subring E} (cl : ∀ f, f ∈ A ↔ f ∈ adjoin O (range z)) (top : ∀ f, f ∈ A₀ ↔ f ∈ adjoin k (range z)) {I : Fin d → κ}
    (i : AlgebraicIndependent k fun b => z (I b)) {a : A} (h : a ≠ 0) {a₀ : A₀} (singleIdentity : a₀.1 = a.1) {f : P →+* A₀}
    (u₀ : ((algebraMap A₀ (Localization.Away a₀)).comp f).Etale) (efImpl : ∀ p, ∃ q, f p = eval₂Hom (matrixInProof_73 top) (zzImpl top ∘ I) q) (L : Type)
    [CommRing L] [Algebra A L] [IsLocalization.Away a L] : ((algebraMap A L).comp (eval₂Hom (matrixInProof_73 cl) (zzImpl cl ∘ I))).Etale := by
  have p' := fun l => matrixInProof_46 (p l) rb'
  let r : ν ⊕ Fin d → _ := Sum.elim g fun b => X (I b)
  have pr : ∀ l, matrixInProof_9 R (map O.subtype (r l)) := Sum.rec p fun b => (map_X O.subtype (I b)).symm ▸ matrixMvPolynomial_2 (by omega) _
  have j₀ : MatrixSuccCondition (matrixInProof_73 top) (zzImpl top) (fun l => map O.subtype (r l)) a₀ := mvPolynomialAlgebraMap_12 (I := I) (subMembership_14 top)
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 u₀).1 (IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors fun u => h (Subtype.ext (singleIdentity.symm.trans (congrArg Subtype.val u))))) efImpl
    (fun q u => Ideal.span_mono (range_subset_iff.2 fun l => by
      exact ⟨⟨.inl l, rfl⟩, (kroneckerMapEqTrace top).2 (e.ge (Ideal.subset_span ⟨l, rfl⟩))⟩) (e.le ((kroneckerMapEqTrace top).1 u))) fun b => ⟨.inr b, map_X _ _⟩
  have j₁ : MatrixSuccCondition (matrixInProof_73 cl) (zzImpl cl) r a := fun j => by
    obtain ⟨N, x, u⟩ := j₀ j
    have v : ∀ i, ∑ l, aeval z (pderiv i (r l)) * (x l).1 = (a ^ N * (Pi.single j 1 : κ → A) i).1 := fun i => by
      have := congrArg Subtype.val (u i)
      simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, evalIffAeval_2, pderiv_map, aevalIdentity_41] at this
      refine this.trans ?_
      by_cases t : i = j <;> simp [t, singleIdentity]
    obtain ⟨w, w1Impl, w2Impl⟩ := o.natDegreeNeEval n p' e (fun i l => pderiv i (r l)) (by simpa using c) (by omega) (fun i l => by
      rw [← pderiv_map]
      exact matrixInProof_46 (primePadicAlgCl_2.matrixDerivative (pr l) r2 i) normLeC) (fun l => (top _).1 (x l).2) fun i => (v i).symm ▸ (cl _).1 (Subtype.prop _)
    refine ⟨N, fun l => ⟨w l, (cl _).2 (w1Impl l)⟩, fun i => Subtype.ext (.trans ?_ ((w2Impl i).trans (v i)))⟩
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, evalIffAeval_2]
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_of_le_nonZeroDivisors L nz
  have := idealEqLog O d
  have u := j₁.existsMvPolynomialTotalDegree (B := L) (I := I) (subMembership_14 cl) (Sum.rec (fun l => .inl ((kroneckerMapEqTrace cl).2 (g0Impl e l))) fun b => .inr ⟨b, rfl⟩)
  have u' := algebraMapEval (B := L) (I := I) (subMembership_14 cl) a ⟨Finset.univ.image g, by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    exact le_antisymm (Ideal.span_le.2 (range_subset_iff.2 fun l => (kroneckerMapEqTrace cl).2 (g0Impl e l))) fun q t => o.cardEqLinearMap n p' e (by omega) ((kroneckerMapEqTrace cl).1 t)⟩
  let := ((algebraMap A L).comp (eval₂Hom (matrixInProof_73 cl) (zzImpl cl ∘ I))).toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) O) L := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((IsLocalization.injective L nz).comp fun q q' t => map_injective _ O.subtype_injective (i (((aevalIdentity_41 _ _ q).trans
      ((aevalEqEval_4 cl _ q).symm.trans ((congrArg Subtype.val t).trans (aevalEqEval_4 cl _ q')))).trans (aevalIdentity_41 _ _ q').symm)))
  exact @etaleInProof _ _ _ _ _ _ _ _ _ u' u
variable {F : ℕ → ℕ} {b R : ℕ} {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
theorem subalgebraSubring (flt : CardConditionCardCondition F) (o : ContainsSpecialLinearImpl b) (l : b ≤ F b) : Ab (F b) fun _ V => ∀ L, existsSingle_2 b ≤ L → SubringLamCondition (subringAlgebraicNumbers V L) b := fun p hp t V v L u =>
  ⟨fun c h => have := P.algebraMapIff_2 (algebraMap AlgebraicNumbersImpl ℂ) h
    ⟨(ForAllDataInProof.denIsIntegral b _ this).2.2.2.2.2.1 p hp (l.trans_lt t) V v, u (IntermediateField.subset_adjoin _ _ this)⟩,
  fun σ μ ν _ _ M n n' q x c e => by
    have d : ∀ y i, (Matrix.of fun i l => map (subringAlgebraicNumbers V L).subtype (M i l)).mulVec y i = ∑ l, map (subringAlgebraicNumbers V L).subtype (M i l) * y l :=
      fun _ _ => rfl
    obtain ⟨y, s, w⟩ := flt σ μ ν b (Matrix.of fun i l => map (subringAlgebraicNumbers V L).subtype (M i l)) o n n' q p hp t V v L u x fun i a => by
      rw [d, e, coeff_map]
      exact ⟨((c i).coeff a).2.1, ((c i).coeff a).2.2⟩
    choose y' s' using fun j => mvPolynomialEqT (O := subringAlgebraicNumbers V L) (P := y j) fun a => ⟨(w j a).1, (w j a).2⟩
    exact ⟨y', fun i => map_injective _ (subringAlgebraicNumbers V L).subtype_injective (by
      simp only [map_sum, map_mul, s']
      rw [← d, s, d, e])⟩⟩
theorem val : ValuationRing (subringAlgebraicNumbers V K) where
  cond' a c := by
    by_cases u : a.1 = 0
    · exact ⟨0, .inr (Subtype.ext (by simp [u]))⟩
    by_cases v : c.1 = 0
    · exact ⟨0, .inl (Subtype.ext (by simp [v]))⟩
    rcases V.mem_or_inv_mem (c.1 / a.1 : AlgebraicNumbersImpl) with h | h
    · exact ⟨⟨_, h, K.div_mem c.2.2 a.2.2⟩, .inl (Subtype.ext (mul_div_cancel₀ _ u))⟩
    · exact ⟨⟨(c.1 / a.1)⁻¹, h, K.inv_mem (K.div_mem c.2.2 a.2.2)⟩, .inr (Subtype.ext ((congrArg (c.1 * ·) (inv_div _ _)).trans
        (mul_div_cancel₀ _ v)))⟩
theorem top (f : T.R) : f ∈ m.A ⊤ ⊤ ↔ f ∈ adjoin AlgebraicNumbersImpl (range m.z) := (proveClosedDistanceConstraints _ f).trans ⟨valuationLeH, fun u => (adjoinIffMvPolynomial.1 u).elim fun P e =>
  (mvPolynomialEqT (O := subringAlgebraicNumbers ⊤ ⊤) (P := P) fun _ => ⟨trivial, trivial⟩).elim fun Q t => adjoinIffMvPolynomial.2 ⟨Q, by rw [← aevalIdentity_41, t, e]⟩⟩
def coeffGt (T : subgroupInProof) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : T.coeffEqSupport V K ≃+* subringAlgebraicNumbers V K :=
  ((subringAlgebraicNumbers V K).equivMapOfInjective _ (algebraMap AlgebraicNumbersImpl T.R).injective).symm
theorem filterIff_4 (c : T.coeffEqSupport V K) : algebraMap AlgebraicNumbersImpl T.R (coeffGt T V K c) = c := congrArg Subtype.val ((coeffGt T V K).symm_apply_apply c)
theorem etaleLam {ν : Type} [Fintype ν] {g : ν → MvPolynomial m.κ (subringAlgebraicNumbers V K)} (o : SubringLamCondition (subringAlgebraicNumbers V K) b) (n : card m.κ ≤ b) (r2 : 2 ≤ R)
    (normLeC : finrankEqSubmodule^[4] R ≤ b) (rb' : R ≤ b) (p : ∀ l, matrixInProof_9 R (map (subringAlgebraicNumbers V K).subtype (g l)))
    (e : RingHom.ker (aeval m.z : _ →ₐ[AlgebraicNumbersImpl] T.R) = Ideal.span (range fun l => map (subringAlgebraicNumbers V K).subtype (g l)))
    (c : card ν + (T.n + 1) + card m.κ * card ν ≤ b) {f : T.R} (hf : f ∈ adjoin AlgebraicNumbersImpl (range m.z)) (I) (a : m.A V K) (l : T.coeffEqSupport V K ≤ m.A V K)
    (y : Fin (T.n + 1) → m.A V K) (singleIdentity : a.1 = f * (m.z (I 0) * m.J I)) (eyImpl : ∀ b, (y b).1 = m.z (I b)) (L : Type) [CommRing L]
    [Algebra (m.A V K) L] [IsLocalization.Away a L] : ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : a = 0
  · have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans h⟩
    exact triv _
  have cl : ∀ f, f ∈ m.A V K ↔ f ∈ adjoin (subringAlgebraicNumbers V K) (range m.z) := proveClosedDistanceConstraints _
  obtain rfl : y = zzImpl cl ∘ I := funext fun b => Subtype.ext (eyImpl b)
  have l₀ : T.coeffEqSupport ⊤ ⊤ ≤ m.A ⊤ ⊤ := fun _ u => Subring.subset_closure (.inl u)
  obtain ⟨K₀, -, k, -⟩ := tendstoGtEval (isLocalizationIdentity_2 m I hf)
  obtain ⟨D, d1, d2, -⟩ := chartImpl m I (right_ne_zero_of_mul fun u => h (Subtype.ext (singleIdentity.trans u)))
  have i : AlgebraicIndependent AlgebraicNumbersImpl fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom AlgebraicNumbersImpl T.R T.Ω)
    (algebraicIndependentGt D (fun b => (d1 b).aevalIff) fun b => (d1 b).valuationStrictBound (algebraMapEqZero_7 (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have := val (V := V) (K := K)
  have u := k ⊤ le_top ⊤ ⊤ rfl ⟨a.1, (top _).2 (valuationLeH ((cl _).1 a.2))⟩ l₀ (zzImpl top ∘ I) singleIdentity (fun _ => rfl) 
    (Localization.Away (⟨a.1, (top _).2 (valuationLeH ((cl _).1 a.2))⟩ : m.A ⊤ ⊤))
  rw [evalIdentity_31 cl l (coeffGt T V K).toRingHom filterIff_4, ← RingHom.comp_assoc]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective (mapEquiv _ (coeffGt T V K)).bijective) (subringMembership o n r2 normLeC rb' p e c cl top i h rfl u
    (fun q => ⟨_, DFunLike.congr_fun (evalIdentity_31 top l₀ ((subringAlgebraicNumbers ⊤ ⊤).subtype.comp (coeffGt T ⊤ ⊤).toRingHom) filterIff_4 _) q⟩) L)
theorem algebIdentity (G : submoduleCompletion F) (mvPolynomialMemP : CardAlgebraicIndependentCondition F) (flt : CardConditionCardCondition F) (h : ModelElimCondition m R) : Ab (F^[3] R) fun _ V => ∀ K, existsSingle_2 (F^[2] R) ≤ K →
    (∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.coeffEqSupport V K' ≤ m.A V K'), a.1 = m.optionEquivLeftEqZero c →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth) ∧
    ((∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.optionEquivLeftEqZero c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) ∧
    ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.coeffEqSupport V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
      a.1 = m.optionEquivLeftEqZero c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale := fun p hp t V v => by
  have l1 : ∀ x, A 1 x ≤ F x := fun x => (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (G.le x)
  have analyticAtInProof : ∀ x, x ≤ F x := fun x => (lt_ack_right 6 x).le.trans (l1 x)
  obtain ⟨⟨o, n, -, n', -⟩, hJImpl⟩ := id h
  have o₁ : ContainsSpecialLinearImpl (F R) := o.trans (analyticAtInProof R)
  have r2 : 2 ≤ F R := le_trans (by norm_num) o₁
  replace n := n.trans (analyticAtInProof R)
  obtain ⟨ν, _, g, c, q, e⟩ := rangeEqTop (b := F R) fun P : MvPolynomial m.κ AlgebraicNumbersImpl => aeval m.z P = 0
  rw [← (mvPolynomialMemP T m R h.1).1] at e
  have : mulIdentity (cardGt o₁) (card m.κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt o₁) T.n 0 := ⟨n'.trans (analyticAtInProof R)⟩
  have : mulIdentity (cardGt o₁) (card ν) 2 := ⟨c.trans (subgroupEquivEval (cardGt o₁) _ _)⟩
  have c1 := (containsSpecialLinearIntermediate o₁ (card ν + (T.n + 1) + card m.κ * card ν)).trans (l1 _)
  have c2 := (containsSpecialLinearIntermediate o₁ (card (Fin (T.n + 1) → m.κ) + card Unit * card ν)).trans (l1 _)
  choose J j1Impl j2Impl using hJImpl
  have H := fun K (u : existsSingle_2 (F (F R)) ≤ K) => subalgebraSubring flt (o₁.trans (analyticAtInProof _)) (analyticAtInProof _) p hp t V v K u
  choose g' e' using fun K u l => mvPolynomialEqT fun a => (H K u).al _ (subringMono ((q l).1.2 a) (analyticAtInProof _))
  choose J' e'' using fun K u I => mvPolynomialEqT fun a => (H K u).al _ (subringMono ((j1Impl I).2 a) ((analyticAtInProof _).trans (analyticAtInProof _)))
  have E := fun K u c => etaleLam (H K u) (n.trans (analyticAtInProof _)) r2 ((powBoundUnfold o₁).trans (l1 _)) (analyticAtInProof _) (fun l => (e' K u l).symm ▸ (q l).1)
    ((funext (e' K u)).symm ▸ e) c1 (adjoinIffMvPolynomial.2 ⟨_, mvPolynomialIdentity_25 m c⟩)
  have hValuationSubringGtPowerSeries : ∀ K u I, aeval m.z (J' K u I) = m.J I := fun K u I => by rw [← aevalIdentity_41, e'', j2Impl]
  have g1 : ∀ K, existsSingle_2 (F (F R)) ≤ K → ∀ I, m.J I ∈ m.A V K := fun K u I => (proveClosedDistanceConstraints _ _).2 (adjoinIffMvPolynomial.2 ⟨_, hValuationSubringGtPowerSeries K u I⟩)
  have g2 : ∀ K, existsSingle_2 (F (F R)) ≤ K → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.optionEquivLeftEqZero c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K u c w => by
    obtain ⟨N, a, a1, a2⟩ := zeroLocusIff m (mulMemAdjoin m) (one_mem _) (fun x z => (m.imm x).elim fun I v => (v.1 (z I)).elim) w
    have s : ∑ I : Fin (T.n + 1) → m.κ, aeval m.z (X (I 0) * J' K u I) * a I = m.optionEquivLeftEqZero c ^ N := by simp only [map_mul, aeval_X, hValuationSubringGtPowerSeries, mul_comm _ (a _), ← a2, mul_one]
    obtain ⟨y, y1Impl, y2⟩ := (H K u).natDegreeNeEval (n.trans (analyticAtInProof _)) (fun l => (e' K u l).symm ▸ matrixInProof_46 (q l).1 (analyticAtInProof _)) ((funext (e' K u)).symm ▸ e)
      (fun (_ : Unit) (I : Fin (T.n + 1) → m.κ) => X (I 0) * J' K u I) c2 (one_le_two.trans (r2.trans (analyticAtInProof _))) (fun _ I => by
        rw [map_mul, map_X, e'']
        exact matrixInProof_46 (matrixInProof_99 n (matrixMvPolynomial_2 (by omega) _) (matrixInProof_46 (j1Impl I) (analyticAtInProof R)) r2) ((powBoundUnfold o₁).trans (l1 _))) a1 fun _ => by
      rw [s]
      exact pow_mem (adjoinIffMvPolynomial.2 ⟨monomial c 1, by simp [aeval_monomial, AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero]⟩) N
    exact ⟨N, fun I => ⟨_, (proveClosedDistanceConstraints _ _).2 (y1Impl I)⟩, by simpa only [map_mul, aeval_X, hValuationSubringGtPowerSeries, mul_comm _ (y _)] using ((y2 ()).trans s).symm⟩
  exact fun K u => ⟨fun K' l c w => algebraMapLocalization m (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' (u.trans l) I))
    (g2 K' (u.trans l) c w) (E K' (u.trans l) c), ⟨g1 K u, g2 K u⟩, fun K' l c _ I a l' y s s' => E K' (u.trans l) c I a l' y s s' _⟩

end PureShimuraBounds.M.LtAckRightIdLeIterateOfIdLeTheory
