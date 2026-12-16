import P.PureShimuraVarieties.GaloisActionOnPoints.GrindMatchScalars

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.IsNilpotentMulLeftMapNhdsEqOfEquivTheory
open Matrix Complex Filter Topology PureShimura.Dt SymplecticEmbeddingZilberPink.B PureShimura.N.AddEqOfEqSubTransposePowTheory
variable {D : Dt} (a : D.IsCompactIndLinearIndependentYData)

section
variable (R : Type) [CommRing R]
def matrixInProof_65 : (Fin a.m → R) →ₗ[R] MatrixMvPolynomialCondition D.n R := Fintype.linearCombination R fun j i => (a.N j i : R)
variable {R}
theorem matrixEqSum_10 (z : Fin a.m → R) : matrixInProof_65 a R z = ∑ j, z j • fun i => (a.N j i : R) := Fintype.linearCombination_apply _ _ _
theorem castRingHomIdentity_9 (y : MatrixMvPolynomialCondition D.n ℤ) : (ad D.L R fun i => y i) = (Int.castRingHom R).mapMatrix (ad D.L ℤ y) := by
  ext p q
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, map_apply, smul_eq_mul, eq_intCast,
    Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem matrixEqCastRingHom_2 (z : Fin a.m → R) : ad D.L R (matrixInProof_65 a R z) = ∑ j, z j • (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N j)) := by
  rw [matrixEqSum_10, matrixIdentity_13, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ← matrixIdentity_13, castRingHomIdentity_9]
theorem aevalEqZero_2 (z : Fin a.m → R) : ad D.L R (matrixInProof_65 a R z) ^ 3 = 0 := by
  simp only [pow_three', matrixEqCastRingHom_2, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
    fun i j k => (a.mvPolynomialNeAeval i j k).2, map_zero, smul_zero, Finset.sum_const_zero]
theorem mvPolynomialNeAeval (z z' : Fin a.m → R) : ad D.L R (matrixInProof_65 a R z) *ᵥ matrixInProof_65 a R z' = 0 := by
  have : ∀ i j, (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N i)) *ᵥ (fun k => (a.N j k : R)) = 0 := fun i j => funext fun k =>
    ((Int.castRingHom R).map_mulVec _ _ k).symm.trans (by rw [(a.mvPolynomialNeAeval i j i).1]; exact map_zero _)
  rw [matrixEqCastRingHom_2, matrixEqSum_10]
  simp only [sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, this, smul_zero, Finset.sum_const_zero]
end
theorem subringExtEqMatrix (z : Fin a.m → ℂ) : a.subringExt z = matrixInProof_65 a ℂ z := (matrixEqSum_10 a z).symm

theorem adjoinEqTop {t : Fin a.m → ℝ} (e : matrixInProof_65 a ℝ t = 0) : t = 0 := by
  have i0 : LinearIndependent ℤ fun j i => (a.N j i : ℚ) := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 a.ind x (funext fun i => Int.cast_injective (α := ℚ) (by simpa using congrFun h i))
  refine funext (Fintype.linearIndependent_iff.1 ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1 i0)) t (funext fun i => ?_))
  simpa [matrixEqSum_10] using congrFun e i

theorem tEqZero_9 {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) {s t : Fin a.m → ℝ}
    (e : ad D.L ℝ y *ᵥ matrixInProof_65 a ℝ s = ad D.L ℝ y ^ 2 *ᵥ matrixInProof_65 a ℝ t) : t = 0 := by
  refine adjoinEqTop a (by_contra fun n => ?_)
  have p := (ptsIff h).2.dotProduct_mulVec_pos n
  have t0 : (ad D.L ℝ (matrixInProof_65 a ℝ t) * ad D.L ℝ (matrixInProof_65 a ℝ t)).trace = 0 :=
    (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left ⟨3, aevalEqZero_2 a t⟩)).eq_zero
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← e, mulVec_add, dotProduct_neg,
    dotProduct_add, traceIdentity, t0, mulVecDotProductEq y, mulVec_smul, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (addEqZero (L := D.L) (matrixInProof_65 a ℝ s)),
    neg_mulVec, neg_neg, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, mvPolynomialNeAeval] at p
  simp at p

theorem ofRealEqComapIdentity_5 (A : FlipCondition D.n ℝ) (v : MatrixMvPolynomialCondition D.n ℝ) : A.map ofReal *ᵥ comapIdentity v = comapIdentity (A *ᵥ v) :=
  funext fun i => (ofRealHom.map_mulVec A v i).symm
theorem matrixEqComapIdentity_6 (z : Fin a.m → ℂ) : matrixInProof_65 a ℂ z = comapIdentity (matrixInProof_65 a ℝ fun j => (z j).re) + I • comapIdentity (matrixInProof_65 a ℝ fun j => (z j).im) :=
  funext fun i => by
    simp only [matrixEqSum_10, comapIdentity, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (-(a.N j i : ℂ)) * re_add_im (z j)

theorem inj {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) {z : Fin a.m → ℂ} (e : D.pm y *ᵥ matrixInProof_65 a ℂ z = 0) : z = 0 := by
  rw [pm, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec, matrixEqComapIdentity_6, comapIdentityEqOfRealHom_2] at e
  simp only [mulVec_add, mulVec_smul, ofRealEqComapIdentity_5, mulVec_mulVec, ← pow_two] at e
  have e1 := tEqZero_9 a h (s := fun j => (z j).re) (t := fun j => (z j).im) (funext fun i => by
    simpa [comapIdentity] using congrArg im (congrFun e i))
  have e2 := tEqZero_9 a h (s := -fun j => (z j).im) (t := fun j => (z j).re) (funext fun i => by
    rw [map_neg, mulVec_neg]
    simpa [comapIdentity] using congrArg re (congrFun e i))
  exact funext fun j => Complex.ext (congrFun e2 j) (congrFun e1 j)

theorem injectiveNotMemRange {x : MatrixMvPolynomialCondition D.n ℝ} (h : x ∈ D.X) : ∃ (k : ℕ) (ξ : Fin k → MatrixMvPolynomialCondition D.n ℂ) (l : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)),
    (∀ i, D.pm x *ᵥ ξ i = ξ i) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ matrixInProof_65 a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l {w | D.pm x *ᵥ w = w} := by
  have s : D.pm x * D.pm x = D.pm x := idealSpanIdentity_2 (expIdentity h)
  let f := (D.pm x).mulVecLin ∘ₗ matrixInProof_65 a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let W' := W ⊓ LinearMap.eqLocus (D.pm x).mulVecLin LinearMap.id
  let b := Module.finBasis ℂ W'
  let T := f.coprod (W'.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ matrixInProof_65 a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e')))
  have injectiveIdentity : ∀ w, D.pm x *ᵥ w = w → ∃ p, T p = w := fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    rw [mulVec_add, show D.pm x *ᵥ f z = f z from (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) s)] at e
    exact ⟨(z, b.equivFun ⟨w', m, add_left_cancel e⟩), congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  refine ⟨_, fun i => (b i).1, l, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p, fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := injectiveIdentity w m
  obtain ⟨p', rfl⟩ := injectiveIdentity w' m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

variable {k : ℕ} (ξ : Fin k → MatrixMvPolynomialCondition D.n ℂ)
def G (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : FlipCondition D.n ℂ := D.e2 (a.subringExt p.1) * D.e2 (∑ i, p.2 i • ξ i)
theorem oneIdentity_126 : D.e2 0 = 1 := by rw [e2, matrixIdentity_13, map_zero]; simp
theorem valueEqZero_21 : G a ξ 0 = 1 := by simp [G, IsCompactIndLinearIndependentYData.subringExt, oneIdentity_126]
theorem submonoidGt_2 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {p : X → (Fin a.m → ℂ) × (Fin k → ℂ)} (h : ElimSubmonoidCondition 𝓡 fun x => (p x).1)
    (h' : ElimSubmonoidCondition 𝓡 fun x => (p x).2) : submonoidInProof_3 𝓡 fun x => G a ξ (p x) := (h.prodIdentity_3 _).e2.mul (h'.prodIdentity_3 _).e2
theorem analyticAtInProof_4 (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : AnalyticAt ℂ (F := submoduleInProof_4 D.n) (G a ξ) p :=
  (submonoidGt_2 a ξ (subalgebraIffAnalyticAt.2 analyticAt_fst) (subalgebraIffAnalyticAt.2 analyticAt_snd)).analyticAtGtPolynomial
theorem tendstoInProof_5 : Tendsto (G a ξ) (𝓝 0) (𝓝 1) := by
  rw [← valueEqZero_21 a ξ]
  exact (analyticAtInProof_4 a ξ 0).continuousAt
variable {ξ}
theorem sumIdentity_239 {x : MatrixMvPolynomialCondition D.n ℝ} (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (u : Fin k → ℂ) : D.pm x *ᵥ ∑ i, u i • ξ i = ∑ i, u i • ξ i := by
  simp only [mulVec_sum, mulVec_smul, hξ]
theorem subringExt_3 (auImpl : SubfieldCountableCondition) (z : Fin a.m → ℂ) : IsUnitCondition D (D.e2 (a.subringExt z)) := (auImpl D).1 _ (subringExtEqMatrix a z ▸ aevalEqZero_2 a z)
theorem lieInProof_4 (auImpl : SubfieldCountableCondition) {x : MatrixMvPolynomialCondition D.n ℝ} (h : x ∈ D.X) (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    IsUnitCondition D (G a ξ p) := mulAssocMulNonsingInvCancelLeft (subringExt_3 a auImpl _) ((auImpl D).1 _ (((auImpl D).2.2 x h).2.1 _ (sumIdentity_239 hξ _)))
theorem fderivInProof_9 (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    fderiv ℂ (F := submoduleInProof_4 D.n) (G a ξ) 0 p = ad D.L ℂ (matrixInProof_65 a ℂ p.1 + ∑ i, p.2 i • ξ i) := by
  have e : ∀ (t : ℂ) Z, D.e2 (t • Z) = 1 + t • (ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2) := fun t Z => by
    rw [e2, matrixIdentity_13, map_smul, ← matrixIdentity_13, _root_.smul_pow]
    module
  have i : (fun t : ℂ => t) ∈ subalgebraInProof_14 (0 : ℂ) := analyticAt_id
  have n : ∀ Z, submonoidInProof_3 (subalgebraInProof_14 (0 : ℂ)) fun t => ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2 := fun Z =>
    (submonoidInProof_3.const _).add (submonoidInProof_3.smul i (submonoidInProof_3.const _))
  refine (fderivIdentity_3 (F := submoduleInProof_4 D.n) (c := (1 : FlipCondition D.n ℂ)) (analyticAtInProof_4 a ξ 0).differentiableAt (((n (matrixInProof_65 a ℂ p.1)).add (n (∑ i, p.2 i • ξ i))).add
    (submonoidInProof_3.smul i ((n (matrixInProof_65 a ℂ p.1)).mul (n (∑ i, p.2 i • ξ i))))).analyticAtGtPolynomial.differentiableAt fun t => ?_).trans ?_
  · have : ∀ A B : FlipCondition D.n ℂ, (1 + t • A) * (1 + t • B) = 1 + t • (A + B + t • (A * B)) := fun A B => by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine Eq.trans ?_ (this _ _)
    rw [zero_add, ← e, ← e, G, subringExtEqMatrix, Prod.smul_fst, map_smul, Finset.smul_sum]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_assoc]
    rfl
  · rw [matrixIdentity_13 (_ + _), map_add]
    simp only [zero_smul, add_zero]
    rfl

theorem slice : SubringSubringExtCondition := fun ch auImpl fixedFieldMemIcc D a x₀ h => by
  obtain ⟨k, ξ, l, hξ, hl, ilImpl⟩ := injectiveNotMemRange a h
  obtain ⟨Φ, analyticAtInProof_2, fderivInProof_4, hConeEquivFrame⟩ := fixedFieldMemIcc D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (auImpl D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, ComapIdentitySubmoduleCondition D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((tendstoInProof_5 a ξ).eventually (hConeEquivFrame _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (lieInProof_4 a auImpl h hξ p)
      ⟨y, e'⟩
  rw [← valueEqZero_21 a ξ] at analyticAtInProof_2 fderivInProof_4
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (analyticAtInProof_2.hasStrictFDerivAt.comp 0 (analyticAtInProof_4 a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := submoduleInProof_4 D.n) (G a ξ) 0 p)) = p
    rw [fderivInProof_9, fderivInProof_4 _ rfl, mulVec_add, sumIdentity_239 hξ, hl]
  refine ⟨k, ξ, hξ, fun O hO => ?_, _, ev.and S.eventually_left_inverse, fun p ⟨⟨y, t, e⟩, i⟩ p' ⟨⟨y', t', e'⟩, i'⟩ x u u' => ?_⟩
  · obtain ⟨y, t, e⟩ := ev.self_of_nhds
    rw [valueEqZero_21] at t
    rw [(c _ _ mulOneOneMulVec (grindInProof h)).1 y t] at e
    have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
    rw [S.map_nhds_eq_of_equiv, ← e] at m
    filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt (c1 x₀ h)) m,
      self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
    have := ilImpl (c2 y t.1).1 (c2 x hx).1 ((congrArg l e).trans f)
    exact ⟨p, o, (c _ _ ((auImpl D).1 _ (n _ (c2 x hx).1)) (c2 x hx).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩
  · rw [← i, ← i', ← e, ← e', ← (c _ _ (lieInProof_4 a auImpl h hξ p) t).1 x u, ← (c _ _ (lieInProof_4 a auImpl h hξ p') t').1 x u']

end PureShimura.N.IsNilpotentMulLeftMapNhdsEqOfEquivTheory
