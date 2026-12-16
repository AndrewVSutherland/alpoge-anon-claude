import P.NumberFieldHouses.PlaneModels.HouseLeSupportHouse
import P.NumberFieldHouses.PlaneModels.MapRingHomRingHomExt
import P.NumberFieldHouses.PlaneModels.AlgebraMapEqLog
import P.NumberFieldHouses.PlaneModels.PolynomialNeNatDegree
import P.NumberFieldHouses.PlaneModels.AlgebraMapDivisibility

noncomputable section
namespace Arithmetic.IntegralPoints.NumberFieldAlgebraicNumbersCondition_6
open NumberField Polynomial IntermediateField Module PlaneModel D

theorem supportMonomialNeZero_3 {R : Type} [CommRing R] [IsDomain R] [CharZero R] (G : MvPolynomial (Fin 2) R)
    (hG0Impl : G ≠ 0) : ∃ κ ≤ G.totalDegree, (supportMonomial_22 G G.totalDegree).eval (κ : R) ≠ 0 := by
  classical
  set N := G.totalDegree with hN
  have hNeInProof : G.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ hG0Impl (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨d, hd, hDLeN⟩ := Finset.exists_mem_eq_sup G.support hNeInProof (fun s ↦ s.sum fun _ e ↦ e)
  have hHLInProof : d 0 + d 1 = N := by
    have h : N = d.sum fun _ e ↦ e := hDLeN
    rw [h, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have hcoeff : (supportMonomial_22 G N).coeff (d 0) = G.coeff d := by
    rw [supportMonomial_22, finset_sum_coeff, Finset.sum_eq_single d]
    · rw [if_pos hHLInProof, coeff_monomial, if_pos rfl]
    · intro b _ hbdImpl
      split_ifs with h
      · rw [coeff_monomial, if_neg]
        intro h0
        apply hbdImpl
        ext k
        fin_cases k
        · exact h0
        · show b 1 = d 1
          omega
      · rfl
    · intro h
      exact absurd hd h
  have hp0 : supportMonomial_22 G N ≠ 0 := fun h ↦ by
    have h' := hcoeff
    rw [h, coeff_zero] at h'
    exact (MvPolynomial.mem_support_iff.mp hd) h'.symm
  have hdegImpl : (supportMonomial_22 G N).natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun b hb ↦ by
    have := addBound_46 le_rfl hb
    split_ifs
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  by_contra hallImpl
  push_neg at hallImpl
  have hsub : ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : R))).val ⊆ (supportMonomial_22 G N).roots := by
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [mem_roots hp0]
    exact hallImpl k (by rw [Finset.mem_range] at hk; omega)
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  omega

theorem powBoundInProof_1913 (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1) ≤
      6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  have hDenLeH : 1 ≤ (d : ℝ) * (H + 1) := by nlinarith
  have h1 : 2 * (δ : ℝ) + 2 ≤ 2 * ((δ : ℝ) + 2) := by linarith
  have h2 : 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) ≤ 2 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
    have h0 : 0 ≤ 2 * (d : ℝ) * (H + 1) := by positivity
    nlinarith
  have h3 : (δ : ℝ) * (δ + 2) + 1 ≤ d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have h4 : (δ : ℝ) * (δ + 2) + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have h5 : ((δ : ℝ) + 2) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (d * (H + 1)) := le_mul_of_one_le_right (by positivity) hDenLeH
    nlinarith
  calc (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1)
      ≤ (2 * ((δ : ℝ) + 2)) * (3 * (d * ((δ : ℝ) + 2) ^ 2 * (H + 1))) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by ring

theorem logLePow_100 (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ ((δ : ℝ) * d + 2) ^ 20 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  set u : ℝ := (δ : ℝ) + 2 with hu
  set D : ℝ := (d : ℝ) with hD
  have hu3 : 3 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hDenLeH : 1 ≤ D * (H + 1) := by nlinarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) = 2 * (δ : ℝ) ^ 3 := by push_cast; ring
  have hnuImpl : 2 * (δ : ℝ) ^ 3 ≤ 2 * u ^ 3 := by gcongr; linarith
  have hPowEqOneLePow_100 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have hUBound_2 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hP : 1 ≤ D * u ^ 6 * (H + 1) := by
    have : 1 ≤ u ^ 6 := one_le_pow₀ hu1
    nlinarith
  have differentiableOnEqExp : Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤ 9 * (D * u ^ 6 * (H + 1)) := by
    have h := Real.log_le_sub_one_of_pos (x := 4 * (2 * (δ : ℝ) ^ 3) + 4) (by positivity)
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  have realInProof_47 : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) ≤ 7 * (D * u ^ 6 * (H + 1)) := by
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  rw [hn]
  have hsum : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤
      16 * (D * u ^ 6 * (H + 1)) := by linarith
  have hnn : 0 ≤ u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) := by
    have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 4 * (2 * (δ : ℝ) ^ 3) + 4 by
      nlinarith [pow_nonneg (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ) 3])
    have h2 : 0 ≤ 6 * D * u ^ 3 * (H + 1) + 1 := by nlinarith
    nlinarith
  have hvImpl : u ≤ (δ : ℝ) * D + 2 := by rw [hu]; nlinarith
  have rationalInProof_3 : D ≤ (δ : ℝ) * D + 2 := by nlinarith
  have hv1 : 1 ≤ (δ : ℝ) * D + 2 := by linarith
  calc 2 * (δ : ℝ) ^ 3 * (u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4))
      ≤ 2 * u ^ 3 * (16 * (D * u ^ 6 * (H + 1))) := mul_le_mul hnuImpl hsum hnn (by nlinarith)
    _ = 32 * D * u ^ 9 * (H + 1) := by ring
    _ ≤ u ^ 4 * D * u ^ 9 * (H + 1) := by
        have : (32 : ℝ) ≤ u ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hu3 4]
        gcongr
    _ = D * u ^ 13 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) * ((δ : ℝ) * D + 2) ^ 13 * (H + 1) := by gcongr
    _ = ((δ : ℝ) * D + 2) ^ 14 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) ^ 20 * (H + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv1 (by norm_num)) (by linarith)

theorem planeModelSized {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : PlaneModel.SizedImpl P n Λ) (hΛ : Λ ≤ Λ') : PlaneModel.SizedImpl P n Λ' :=
  ⟨h.1, fun k ↦ ⟨(h.2 k).1, fun j ↦ ((h.2 k).2 j).trans hΛ⟩⟩

set_option maxHeartbeats 800000 in
theorem sMemEval (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
    (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω) (d : ℕ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) (Λ : ℝ)
    (hΛ : ((δ : ℝ) * d + 2) ^ 20 * (H + 1) ≤ Λ) (c : 𝓞 K) (hc : c ≠ 0) (G₀ : MvPolynomial (Fin 2) (𝓞 K))
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (c : K) * G)
    (logMax_18 : ∀ finsuppAntidiagIffDegree, Real.log (max 1 (house ((G₀.coeff finsuppAntidiagIffDegree : 𝓞 K) : K))) ≤ 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1))
    (hδ : G.totalDegree ≤ δ) (hgen : PrimeWittVectorCondition (MvPolynomial.map i G) x y) :
    ∃ (M : ModelInProof K δ Λ) (C : MvPolynomialPolynomialConstBallData Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ Λ ∧ C.t = x - κ * y ∧
      M.FilterCondition i C (algebraMap AlgebraicNumbers Ω (i a₀) * y) ∧ inrIdentitySubmodule M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → valueImpl (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0 := by
  obtain ⟨hirr, hx, hxy, oneLeExpExp⟩ := hgen
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hfdefImpl
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h ↦ Polynomial.map_injective f hf h
  have hcKImpl : (c : K) ≠ 0 := fun h ↦ hc (halg (by simpa using h))
  have hFeqImpl : MvPolynomial.map f G₀ = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [hfdefImpl, ← MvPolynomial.map_map, hG₀, map_mul, MvPolynomial.map_C]
  have hFirrImpl : Irreducible (MvPolynomial.map f G₀) := by
    rw [hFeqImpl]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero i).mpr hcKImpl)).map MvPolynomial.C)).mpr hirr
  have hMvPolynomialEqMapMul : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) = 0 := by rw [hFeqImpl, map_mul, oneLeExpExp, mul_zero]
  have hHFirrDistinct : G₀ ≠ 0 := fun h ↦ hFirrImpl.ne_zero (by rw [h, map_zero])
  have hValueNonneg : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hδ)
  set N := G₀.totalDegree with hXIdentity_2
  have hN1 : 1 ≤ N := by
    by_contra h0
    have inlInr : N = 0 := by omega
    have hc0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp inlInr
    rw [hc0, MvPolynomial.map_C] at hFirrImpl
    by_cases hz : f (G₀.coeff 0) = 0
    · exact hFirrImpl.ne_zero (by rw [hz, map_zero])
    · exact hFirrImpl.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  have hδ1 : 1 ≤ δ := hN1.trans hValueNonneg
  obtain ⟨κ, hMulEqMulLeMulOfNonnegLeft_4, ha0⟩ := supportMonomialNeZero_3 G₀ hHFirrDistinct
  set a₀ : 𝓞 K := (supportMonomial_22 G₀ N).eval (κ : 𝓞 K) with ha₀
  set g := mvPolynomialDvdAeval G₀ N a₀ κ with hg
  obtain ⟨hmonImpl, hCoeffLeN⟩ := monicEqN_3 G₀ N a₀ (κ : 𝓞 K) hN1 le_rfl
  have coeffInProof_52 : inrIdentitySubmodule g N := coeffXMulOne G₀ N a₀ (κ : 𝓞 K) le_rfl
  have hA : f a₀ ≠ 0 := (map_ne_zero_iff f hf).mpr ha0
  have hA' : algebraMap AlgebraicNumbers Ω (f a₀) ≠ 0 := (_root_.map_ne_zero _).mpr hA
  have logHeightLeFinrank : MvPolynomial.eval₂ ((algebraMap AlgebraicNumbers Ω).comp f) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) =
        MvPolynomial.eval₂ ((algebraMap AlgebraicNumbers Ω).comp f) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rw [← h, hMvPolynomialEqMapMul]
  have hvalImpl : g.eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp f) (x - κ * y)) (algebraMap AlgebraicNumbers Ω (f a₀) * y) = 0 := by
    have h := supportMonomialIdentity_8 ((algebraMap AlgebraicNumbers Ω).comp f) G₀ N (κ : 𝓞 K) hN1 le_rfl (x - κ * y) y
    rw [map_natCast, sub_add_cancel, logHeightLeFinrank, mul_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hA'
    · exact h
  have htrImpl := transcendentalAlgebraicNumbers f g hmonImpl x y (f a₀) hA κ hx hvalImpl
  have hgen2 := algebraicNumbersEqTop_2 x y (f a₀) hA κ hxy
  have hirr2 := irreducibleMvPolynomial_2 f G₀ N κ hN1 le_rfl hA hFirrImpl
  have hMap_2 : MvPolynomial.aeval ![x - κ * y, algebraMap AlgebraicNumbers Ω (f a₀) * y] (mvPolynomialInProof_327 (g.map (mapRingHom f))) = 0 := by
    rw [mvPolynomialEqEval_16]
    exact hvalImpl
  obtain ⟨C', hMapRingHom_17, hMapRingHom_9⟩ := isAdmissibleEqRange _ _ _ 0 htrImpl hgen2 hMap_2 hirr2
  have hNatDegreeIdentity_18 : C'.transcendentalEqFinrank = N := by
    rw [hMapRingHom_9, polynomialEqP, natDegree_map_eq_of_injective hfK, hCoeffLeN]
  have heq : AlgebraicNumbers⟮x - κ * y⟯ = AlgebraicNumbers⟮C'.t⟯ := by
    rw [hMapRingHom_17, map_zero, sub_zero]
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · have h := inv_mem (mem_adjoin_simple_self AlgebraicNumbers (x - κ * y)⁻¹)
      rwa [inv_inv] at h
    · exact inv_mem (mem_adjoin_simple_self AlgebraicNumbers _)
  have hfin : FiniteDimensional AlgebraicNumbers⟮x - κ * y⟯ Ω := by rw [heq]; exact C'.finite
  have : AlgebraicFunctionFields.V.submoduleInProof_4 AlgebraicNumbers Ω := ⟨⟨x - κ * y, htrImpl, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers Ω).injective
  have hsep : FunctionFieldDifferentials.CoeffSubfieldCondition AlgebraicNumbers (x - κ * y) := ⟨htrImpl, inferInstance⟩
  let C : MvPolynomialPolynomialConstBallData Ω := ⟨x - κ * y, htrImpl, hfin, FunctionFieldDifferentials.derivationRatFunc AlgebraicNumbers (x - κ * y), FunctionFieldDifferentials.oneIdentity_3 hsep⟩
  have connectedComponentInInProof_2 : C.transcendentalEqFinrank = N := by
    show finrank AlgebraicNumbers⟮x - κ * y⟯ Ω = N
    rw [heq]
    exact hNatDegreeIdentity_18
  have hTrdegLeCard : Function.Injective (aeval C.t : AlgebraicNumbers[X] →ₐ[AlgebraicNumbers] Ω) := transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) = eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp f) C.t := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_ <;> simp
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (algebraMap AlgebraicNumbers Ω (f a₀) * y) = 0 := by
    rw [eval₂_map, hcomp]
    exact hvalImpl
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.transcendentalEqFinrank := by
    rw [natDegree_map_eq_of_injective hfK, hCoeffLeN, connectedComponentInInProof_2]
  have hMapRingHomIdentity_3 := aevalToRingHom C (g.map (mapRingHom f)) (hmonImpl.map _) _ hp0 hpdeg hgen2
  rw [Polynomial.map_map] at hMapRingHomIdentity_3
  set L₀ : ℝ := 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) with hnGe
  have hL0Impl : 0 ≤ L₀ := by positivity
  have hE : ∀ finsuppAntidiagIffDegree, house ((G₀.coeff finsuppAntidiagIffDegree : 𝓞 K) : K) ≤ Real.exp L₀ := fun finsuppAntidiagIffDegree ↦ by
    have h := logMax_18 finsuppAntidiagIffDegree
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  have hNatDegreeBound_2 : N ≤ δ := hValueNonneg
  obtain ⟨isPrimeMemOrMem, hgs⟩ := houseLeSupportHouse_3 G₀ hN1 hNatDegreeBound_2 le_rfl hMulEqMulLeMulOfNonnegLeft_4 (Real.one_le_exp hL0Impl) hE
  set BbImpl : ℝ := 2 * Real.exp L₀ * ((δ : ℝ) + 1) ^ (δ + 2) with hBBound_6
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have hByIdentity_559 : 1 ≤ BbImpl := by
    have h1 : 1 ≤ ((δ : ℝ) + 1) ^ (δ + 2) := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp L₀ := Real.one_le_exp hL0Impl
    rw [hBBound_6]; nlinarith
  have hLogBound_43 : Real.log BbImpl ≤ L₀ + δ * (δ + 2) + 1 := by
    rw [hBBound_6, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_pow]
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
    have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
      linarith [Real.log_le_sub_one_of_pos (x := (δ : ℝ) + 1) (by positivity)]
    have h3 : ((δ + 2 : ℕ) : ℝ) * Real.log ((δ : ℝ) + 1) ≤ ((δ : ℝ) + 2) * δ := by
      push_cast; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  set mapRingHomInProof_5 : ℝ := 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) with mapRingHomInProof_4
  have hMapRingHom_6 : 0 ≤ mapRingHomInProof_5 := by positivity
  have hLogEqBy_259 : (2 * δ + 2 : ℕ) * Real.log BbImpl ≤ mapRingHomInProof_5 := by
    have h := powBoundInProof_1913 δ d hδ1 hd H hH
    have h0 : 0 ≤ Real.log BbImpl := Real.log_nonneg hByIdentity_559
    calc ((2 * δ + 2 : ℕ) : ℝ) * Real.log BbImpl ≤ (2 * (δ : ℝ) + 2) * (L₀ + δ * (δ + 2) + 1) := by
          push_cast; exact mul_le_mul_of_nonneg_left hLogBound_43 (by positivity)
      _ ≤ mapRingHomInProof_5 := h
  have hsize : ∀ k j, Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ mapRingHomInProof_5 := fun k j ↦ by
    have h1 := (houseLeSupportHouse g k j).trans hgs
    calc Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ Real.log (BbImpl ^ (2 * δ + 2)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ hByIdentity_559) h1)
      _ = (2 * δ + 2 : ℕ) * Real.log BbImpl := Real.log_pow _ _
      _ ≤ mapRingHomInProof_5 := hLogEqBy_259
  have hLogEqBy_31 : Real.log (max 1 (house (a₀ : K))) ≤ mapRingHomInProof_5 := by
    calc Real.log (max 1 (house (a₀ : K))) ≤ Real.log BbImpl := Real.log_le_log (by positivity) (max_le hByIdentity_559 isPrimeMemOrMem)
      _ ≤ (2 * δ + 2 : ℕ) * Real.log BbImpl := le_mul_of_one_le_left (Real.log_nonneg hByIdentity_559) (by
          push_cast; linarith)
      _ ≤ mapRingHomInProof_5 := hLogEqBy_259
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := fun k ↦ by
    rw [hCoeffLeN]
    by_cases hk : g.coeff k = 0
    · rw [hk, natDegree_zero]; exact Nat.zero_le _
    · have h := coeffInProof_52 k hk
      have : N - k ≤ δ * (N - k) := Nat.le_mul_of_pos_left _ hδ1
      omega
  obtain ⟨B, Δ, hrootsInProof_8, hΔ, hDerivationDim, hNatDegreeEqBy_2⟩ := polynomialNeNatDegree g δ mapRingHomInProof_5 hMapRingHom_6 hmonImpl (by rw [hCoeffLeN]; exact hN1)
    (by rw [hCoeffLeN]; exact hNatDegreeBound_2) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), hTrdegLeCard.comp hfK, hMapRingHomIdentity_3⟩
  have realInProof_47 : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (mapRingHomInProof_5 + 1) := by positivity
  obtain ⟨R, hMapRingHom_8, toExtInProof_20, hMapRingHom_7⟩ := algebraMapDivisibility Δ (2 * δ ^ 3) _ realInProof_47 hΔ hNatDegreeEqBy_2
  have hfinalImpl := logLePow_100 δ d hδ1 hd H hH
  have finrankInProof_24 : ((δ : ℝ) + 2) ^ 3 * (mapRingHomInProof_5 + 1) ≤ Λ := by
    have hLogNonneg : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have hn : (1 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * δ ^ 3 := by have := Nat.one_le_pow 3 δ hδ1; omega
      exact_mod_cast this
    have h := le_mul_of_one_le_left (add_nonneg realInProof_47 hLogNonneg) hn
    linarith
  have hPowEqBy_521 : mapRingHomInProof_5 ≤ ((δ : ℝ) + 2) ^ 3 * (mapRingHomInProof_5 + 1) := by
    have : 1 ≤ ((δ : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hCardEqBy_44 : ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (mapRingHomInProof_5 + 1) + Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ Λ :=
    hfinalImpl.trans hΛ
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hSizedEqBy : PlaneModel.SizedImpl g (2 * δ ^ 3) Λ := by
    refine ⟨by rw [hCoeffLeN]; nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ], fun k ↦ ⟨?_, fun j ↦
      (hsize k j).trans (hPowEqBy_521.trans finrankInProof_24)⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [hCoeffLeN]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  have hCardIdentity_17 : inrIdentitySubmodule g g.natDegree := by rw [hCoeffLeN]; exact coeffInProof_52
  refine ⟨⟨g, B, Δ, R, hmonImpl, by rw [hCoeffLeN]; exact hNatDegreeBound_2, hw, hrootsInProof_8, hΔ, hMapRingHom_8, toExtInProof_20,
    ⟨hSizedEqBy, planeModelSized hDerivationDim finrankInProof_24, planeModelSized hNatDegreeEqBy_2 finrankInProof_24, planeModelSized hMapRingHom_7 hCardEqBy_44⟩⟩,
    C, κ, a₀, hMulEqMulLeMulOfNonnegLeft_4.trans hNatDegreeBound_2, ha0, hLogEqBy_31.trans (hPowEqBy_521.trans finrankInProof_24), rfl, ⟨hvalImpl, hgen2, connectedComponentInInProof_2.trans hCoeffLeN.symm⟩,
    hCardIdentity_17, ?_⟩
  intro P hP
  have h := supportMonomialIdentity_8 (algebraMap (𝓞 K) K) G₀ N (κ : 𝓞 K) hN1 le_rfl (P 0 - κ * P 1) (P 1)
  rw [map_natCast, sub_add_cancel] at h
  have hP' : (![P 0, P 1] : Fin 2 → K) = P := by
    funext k
    fin_cases k <;> rfl
  have hMvPolynomialIdentity_10 : MvPolynomial.eval₂ (algebraMap (𝓞 K) K) ![P 0, P 1] G₀ = 0 := by
    rw [hP', ← MvPolynomial.eval_map, hG₀, map_mul, MvPolynomial.eval_C, hP, mul_zero]
  rw [hMvPolynomialIdentity_10, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ((map_ne_zero_iff _ halg).mpr ha0)
  · exact h

theorem _root_.Arithmetic.IntegralPoints.supportCoeff_19 : NumberFieldAlgebraicNumbersCondition_6 := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  obtain ⟨m, G₀, hm, hG₀, -, logMax_18⟩ := algebraMapEqLog G δ H hδ hH
  have hH0 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, show AbcStatement.ht (0 : K) = 0 by simp [AbcStatement.ht, Height.logHeight₁_zero]] at h
  have hm0 : (m : 𝓞 K) ≠ 0 := by exact_mod_cast hm.ne'
  have hAlgebraMapEqMvPolynomial : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (((m : 𝓞 K) : K)) * G := by
    rw [hG₀, MvPolynomial.smul_eq_C_mul]
    simp
  exact sMemEval δ K i G Ω x y (finrank ℚ K) Module.finrank_pos H hH0 _ (by push_cast; exact le_rfl) (m : 𝓞 K) hm0 G₀
    hAlgebraMapEqMvPolynomial logMax_18 hδ hgen

end Arithmetic.IntegralPoints.NumberFieldAlgebraicNumbersCondition_6
