import P.MixedShimuraVarieties.MixedCaseAssembly.Matrix
import P.MixedShimuraVarieties.MixedCaseAssembly.MonoSubfield
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixSpanBoundCondition
open MvPolynomial Filter OptimalSubvarieties
open Matrix hiding vec
open SiegelModularVarieties (IdealIndRenameBindData Pt ex)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

section
variable {κ κ' ι ι' : Type} {K : Subfield ℂ} {x : κ → ℂ} {x' : κ' → ℂ} {y : ι → ℂ}
theorem detIdentityBound_30 (n' : x' ≠ 0) : detIdentity_2 K x ≤ detIdentity_2 K (matrixInProof_26 x x') := by
  obtain ⟨o, h⟩ := Function.ne_iff.1 n'
  refine sup_le le_sup_left (Subfield.closure_le.2 ?_)
  rintro _ ⟨c₀, c, rfl⟩
  have := algebraMapMembership_2 K (matrixInProof_26 x x') (c₀, o) (c, o)
  rwa [matrixEqMul_29, div_self h, mul_one] at this
theorem matrixMemDetIdentity (n : x ≠ 0) (n' : x' ≠ 0) (h : ∀ c₀ c, y c / y c₀ ∈ detIdentity_2 K x) (c₀ c) :
    matrixInProof_26 y x' c / matrixInProof_26 y x' c₀ ∈ detIdentity_2 K (matrixInProof_26 x x') := by
  obtain ⟨o, ho⟩ := Function.ne_iff.1 n
  have := algebraMapMembership_2 K (matrixInProof_26 x x') (o, c₀.2) (o, c.2)
  rw [matrixEqMul_29, div_self ho, one_mul] at this
  rw [matrixEqMul_29]
  exact mul_mem (detIdentityBound_30 n' (h _ _)) this
theorem eRkIdentity_2 (R : ratFuncAlgebraicClosure) [Fintype κ] [Fintype ι] [IsAlgClosed K] {n : ℕ} {t : Fin n → ℂ} (k1Impl : AlgebraicIndependent ℚ t)
    (k4 : ∀ j, t j ∈ K) (k5 : ∀ s ∈ K, IsAlgebraic (Subfield.closure (Set.range t)) s) (x0 : x ≠ 0) (y0Impl : y ≠ 0)
    (h1 : ∀ j, t j ∈ detIdentity_2 AlgebraicNumbersImpl x) (h2 : ∀ E c₀ c, y c / y c₀ ∈ detIdentity_2 E x)
    (h3 : ∀ E, (∀ j, t j ∈ E) → ∀ c₀ c, x c / x c₀ ∈ detIdentity_2 E y) : finrankLeMinpoly AlgebraicNumbersImpl x = finrankLeMinpoly K y + n := by
  have t0 : (fun o : Option (Fin n) => o.elim 1 t) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have algebraMapAddApply : ∀ E : Subfield ℂ, (∀ j, t j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 t / o'.elim 1 t : ℂ) ∈ E :=
    fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
  generalize hK₀ : detIdentity_2 AlgebraicNumbersImpl (fun o : Option (Fin n) => o.elim 1 t) = K₀
  have padicAlgCl_21 : ∀ j, t j ∈ K₀ := fun j => by
    have := algebraMapMembership_2 AlgebraicNumbersImpl (fun o : Option (Fin n) => o.elim 1 t) none (some j)
    rw [hK₀] at this; simpa using this
  have aMemIntermediateField_2 : K₀ ≤ K := by
    rw [← hK₀]
    exact sup_le (algebraicClosureLeMvPolynomial K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact algebraMapAddApply K k4 _ _))
  have r1 := (R _ _ AlgebraicNumbersImpl _ _ t0 x0).2.1
  have r2 := (R _ _ AlgebraicNumbersImpl _ _ x0 t0).2.2.1.1 fun o o' => isAlgebraicInProof_5 (algebraMapAddApply _ h1 _ _)
  have addBound := unfoldAlgebraicIndependentLe R x0 y0Impl fun i i' => isAlgebraicInProof_5 (h2 K₀ i i')
  have zMod_4 := unfoldAlgebraicIndependentLe R y0Impl x0 fun i i' => isAlgebraicInProof_5 (h3 K₀ padicAlgCl_21 i i')
  have hboundaryEq := ((R _ _ K₀ _ _ y0Impl y0Impl).2.2.2 K aMemIntermediateField_2).2 fun s hs =>
    isAlgebraicAdjoin_3 (Subfield.closure_le.2 (Set.range_subset_iff.2 padicAlgCl_21)) (k5 s hs)
  rw [algebraicNumbersEqN R k1Impl, hK₀] at r1
  omega
theorem evalIffFilter_3 {α : ι → ι' →₀ ℕ} {N k : ℕ} (hN : ∀ i, (α i).degree = N) (π : ι' → κ) {t : ι' → ℂ} (ht : ∀ i, t i ∈ K)
    {𝒰 : Ultrafilter ℕ} {u : ℕ → κ → ℂ} {v : ℕ → κ' → ℂ} {c c'} (h : OverEvalCondition K 𝒰 (fun m => Sum.elim (fun i => u m i / u m c)
      fun i => v m i / v m c') (Sum.elim (fun i => x i / x c) fun i => x' i / x' c'))
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), u m c ≠ 0 ∧ v m c' ≠ 0) (h0 : x c ≠ 0) (h0Impl : x' c' ≠ 0) {P : MvPolynomial (ι × κ') ℂ}
    (hP : P.IsHomogeneous k) (o : Over K P) : eval (matrixInProof_26 (optionEquivLeftEqZero α fun i => x (π i) * t i) x') P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (matrixInProof_26 (optionEquivLeftEqZero α fun i => u m (π i) * t i) (v m)) P = 0 := by
  have e : ∀ (x : κ → ℂ) (y : κ' → ℂ), x c ≠ 0 → y c' ≠ 0 → (eval (matrixInProof_26 (optionEquivLeftEqZero α fun i => x (π i) * t i) y) P = 0 ↔
      eval (matrixInProof_26 (optionEquivLeftEqZero α fun i => x (π i) / x c * t i) fun i => y i / y c') P = 0) := fun x y a b =>
    evalIff_2 (θ := id) (K := Set.univ) ⟨k, P, hP, fun _ => trivial, rfl⟩ (matrixInProof_506 (powNeZeroDegreeIdentity hN ⟨x c, a, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ a]⟩) (mulDivMulLeftMulNeZeroIffLeftEq b))
  have := h.accCard (fun i : ι × κ' => bind₁ (fun j => X (.inl (π j)) * C (t j)) (monomial (α i.1) 1) * X (.inr i.2))
    (fun i => (overBind (specIff.2 ⟨monomial (α i.1) 1, by simp⟩) _ fun j => (overMvPolynomial K _).mul (overMvPolynomial_2 (ht j))).mul
      (overMvPolynomial K _)) P o
  simp only [map_mul, evalIdentity_8, eval_X, eval_C, ← evalIdentity_203 α, Sum.elim_inl, Sum.elim_inr] at this
  exact (e x x' h0 h0Impl).trans (this.trans (eventually_congr (ev.mono fun m y => (e _ _ y.1 y.2).symm)))
end

theorem supIdentityMemDetIdentity (a : SubmoduleFrameSubalgebraEmbGraphData) {g r M n k : ℕ} {c 𝒯} (hg : ValuationCondition g M c 𝒯) {𝔲 : OptimalSubvarieties.Sub r} {subInProof_188 : OptimalSubvarieties.Sub (r + n)} (D : OptimalSubvarieties.distLeAdd g r M 𝔲)
    (D' : OptimalSubvarieties.distLeAdd g (r + n) M subInProof_188) (hu : ∀ S', S' ∈ subInProof_188 ↔ ∃ S ∈ 𝔲, S' = (finrankStrictBound r n)ᵀ * S * finrankStrictBound r n) {κ w : Fin n → ℂ}
    (hw : ∀ j, ex (w j / 2) = κ j + k) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (hX : supIdentity T w ∈ detEqUniv g (r + n)) :
    (∀ j, κ j ∈ detIdentity_2 AlgebraicNumbersImpl (D'.θ (supIdentity T w))) ∧ ∀ E, (∀ i i', D.θ T i' / D.θ T i ∈ detIdentity_2 E (D'.θ (supIdentity T w))) ∧
      ((∀ j, κ j ∈ E) → ∀ i i', D'.θ (supIdentity T w) i' / D'.θ (supIdentity T w) i ∈ detIdentity_2 E (D.θ T)) := by
  choose ρ hρ using inlIdentityIdentity_2 (r := r) (n := n)
  choose ι complexInProof_18 ι2 using inlIdentityEqZero (r := r) n
  obtain ⟨c₀, h₀⟩ := ((a.b.extInProof_2 g r M c 𝒯 hg).off T hT).2 none
  refine ⟨fun j => ?_, fun E => ⟨fun i i' => ?_, fun hE i i' => ?_⟩⟩
  · let o : Ox (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
    have v1 : ∀ i, inlIdentity o (Fin.castAdd n i) = inlIdentity none i := fun i => by simp [o, inlIdentity, castAddNeNatAdd_3]
    have := detIdentityMembership_2 D' AlgebraicNumbersImpl hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
      ⟨by simp, fun S' hS' => by
        obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mulEqCastAdd (castAddIdentity_2 n), mulEqCastAdd (castAddIdentity_2 n)]
        simp only [v1]; rfl⟩
    simp only [aevalEqZero, Finsupp.prod_single_index, pow_zero, pow_one] at this
    rw [supIdentityEqInlIdentity a.l a.b.hB1 hT _ v1, supIdentityEqInlIdentity a.l a.b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
      Finset.prod_eq_single j (fun j' _ h => by simp [o, inlIdentity, h, ex]) (by simp)] at this
    have e1 : inlIdentity o (Fin.natAdd r j) = 1 := by simp [o, inlIdentity]
    simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
    simp only [inlIdentity, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
      Finset.prod_const_one, div_one] at this
    simpa using sub_mem this (natCast_mem _ k)
  · have := detIdentityMembership_2 D' E hX (mapDomainInProof_3 (fun x => (ι x.1, x.2)) (fun S' hS' => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact ⟨S, hS, fun x => by rw [mulEqCastAdd (castAddIdentity_2 n)]; simp only [complexInProof_18]⟩) (D.hom i' i))
    have e : ∀ x : elimAddCases g r M, co M (supIdentity T w) (ι x.1, x.2) = co M T x := fun x => by
      rw [supIdentityEqInlIdentity a.l a.b.hB1 hT _ (complexInProof_18 x.1)]; simp [ι2, ex]
    simp only [castSuccIdentity, e] at this
    exact this
  · have := detIdentityMembership_2 D E hT (mapDomainInProof_3 (fun x => (ρ x.1, x.2)) (fun S hS =>
      ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [mulEqCastAdd (castAddIdentity_2 n)]; simp only [hρ]⟩) (D'.hom i' i))
    have e : co M (supIdentity T w) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => supIdentityEqInlIdentity a.l a.b.hB1 hT _ (hρ x.1) x.2
    have arithmeticSchemeSetting : ∀ β, aevalEqZero (fun x : elimAddCases g (r + n) M => ∏ j, ex ((inlIdentity x.1 (Fin.natAdd r j) : ℂ) *
        (w j * inlIdentity x.1 (Fin.natAdd r j)) / 2)) β ∈ detIdentity_2 E (D.θ T) := fun β =>
      prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ detIdentity_2 E _) (prod_mem fun j _ => by
        rcases inlIdentityIdentity_3 x.1 (Fin.natAdd r j) with h | h
        · simp [h, ex]
        · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k))) _
    simp only [castSuccIdentity] at this
    change aevalEqZero _ _ / aevalEqZero _ _ ∈ _
    rw [e, toNatIdentity_2, toNatIdentity_2, mul_div_mul_comm]
    exact mul_mem this (div_mem (arithmeticSchemeSetting _) (arithmeticSchemeSetting _))

theorem monoDepGt_3 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) : ClsConditionCondition_3 := by
  intro l1 _ _ al S g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (PrimesPminLogPminData.depGt (a.b.conjInProof_8 g) (PrimesPminLogPminData.depGt (a.emb g) (al g)))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, mu, em, al⟩ maxLeMaxRightMap f ⟨r, 𝔲, D, B⟩ n κ K k1Impl k2Impl k4 k5
  have boundedDegreePolynomial := ((S.C B.D).base M M0 maxLeMaxRightMap).1
  let φ : subalgebraInProof_3 r ℚ →ₗ[ℚ] subalgebraInProof_3 (r + n) ℚ :=
    { toFun := fun S => (finrankStrictBound r n)ᵀ * S * finrankStrictBound r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (finrankStrictBound r n)ᵀ * S * finrankStrictBound r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  have fr := (Submodule.equivMapOfInjective φ (fun S S' e => (mulEqS (castAddIdentity_2 n) S).symm.trans
    ((congrArg (finrankStrictBound r n * · * (finrankStrictBound r n)ᵀ) e).trans (mulEqS (castAddIdentity_2 n) S'))) 𝔲).finrank_eq
  generalize 𝔲.map φ = subInProof_188 at hu fr
  obtain ⟨D'⟩ := mu (r + n) subInProof_188 fun S' h => by
    obtain ⟨S, h', rfl⟩ := (hu S').1 h
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, (D.symm S h').eq, Matrix.mul_assoc]
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => k1Impl.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * Complex.I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu k1Impl K w k2Impl k4 k5 hw
  choose π τ finiteIndexInProof_31 hMapRingHomIdentity_2 using e1
  refine ⟨⟨r + n, subInProof_188, D', B⟩, fun k p => (supIdentity p.1 (w k), p.2), fun p hp => ?_, fun 𝒰 p hp => ?_⟩
  · have sd : ∀ r 𝔲 (D : OptimalSubvarieties.distLeAdd g r M 𝔲), ∀ p ∈ B.X r, (f ⟨r, 𝔲, D, B⟩).aevalIdentity_2.sd p + Module.finrank ℚ 𝔲 + SiegelModularVarieties.sd (rankLeMinpoly p.1) =
        minpolyIdentity (lieInProof_2 𝔲 p.1) p.1 + B.E.sd (B.filterInProof_4 p) := fun r 𝔲 D p hp =>
      let L := (l1 g r B).1 𝔲 D.symm p hp
      (congrArg (· + _) (al r 𝔲 D maxLeMaxRightMap B _ _ _ boundedDegreePolynomial _ p (((l1 g r B).2 _ p).1 L.1).1 le_sup_right).2).trans L.2.2.2
    have ar : ∀ {s s' u t m m' e : ℕ}, s + u + t = m + e → s' + u + t = m' + e →
        (m' ≤ m + n → s' ≤ s + n) ∧ (m + n ≤ m' → s + n ≤ s') := by omega
    have s2 := fun k => ar (sd r 𝔲 D p hp) (by
      have t : rankLeMinpoly (supIdentity p.1 (w k)) = rankLeMinpoly p.1 :=
        (distBoundEqMorGt a.l (pullEqMorGt a.l _ hp.1).1 (isSymm_diagonal _)).2.1.trans (pullEqMorGt a.l _ hp.1).2.1
      have := sd _ _ D' (supIdentity p.1 (w k), p.2) ⟨(hMapRingHomIdentity_2 k _ hp.1).1, hp.2⟩
      rwa [← fr, SubmoduleFinAttributeCandData.filterInProof_4, t] at this)
    obtain ⟨e3Impl, k, e4⟩ := e2 _ hp.1
    refine ⟨fun k => ⟨⟨(hMapRingHomIdentity_2 k _ hp.1).1, hp.2⟩, ?_, (s2 k).1 (e3Impl k).2⟩, k, ((s2 k).1 (e3Impl k).2).antisymm ((s2 k).2 e4)⟩
    obtain ⟨u1, primrecGtUnpair⟩ := supIdentityMemDetIdentity a hg D D' hu (hw k) hp.1 (hMapRingHomIdentity_2 k _ hp.1).1
    have n1 := D.evalIffFilter hp.1
    have n2Impl := D'.evalIffFilter (hMapRingHomIdentity_2 k _ hp.1).1
    have toNNRealSubmodule := boundedDegreePolynomial.model.ne _ hp.2
    exact eRkIdentity_2 a.k.hRK k1Impl k4 k5 (matrixNeZero_7 n2Impl toNNRealSubmodule) (matrixNeZero_7 n1 toNNRealSubmodule) (fun j => detIdentityBound_30 toNNRealSubmodule (u1 j))
      (fun E => matrixMemDetIdentity n2Impl toNNRealSubmodule (primrecGtUnpair E).1) fun E h => matrixMemDetIdentity n1 toNNRealSubmodule ((primrecGtUnpair E).2 h)
  · have hc : Countable (Subfield.closure (Set.range κ)) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
    obtain ⟨⟨finiteSet, hm⟩, hd⟩ := a.b.conjInProof_5 g r M c 𝒯 hg
    have hd' := algebraicNumbers_5 a.G.f.subgroupInProof_21 (fun i => ((x.differentiableMulVecLin B.D).2.1 _ (boundedDegreePolynomial.differentiableAtGtTop i).1).1) boundedDegreePolynomial.model.ne fun z h =>
      closure_mono (fun _ m => by exact ⟨m.1.1, fun i j => addBoundLieClosure a x y _ _ M _ M0 maxLeMaxRightMap m.2 j i⟩)
        ((x.lieClosure B.D).2.2 ⊤ z ⟨h, fun _ _ _ _ => trivial, PureShimura.L.yMemSubmodule⟩)
    obtain ⟨c₀, T, hT, ev⟩ := filterNeProd hm 𝒰 fun m => (hp m).1
    obtain ⟨tagInProof_10, T', hT', evalEqZero_5⟩ := filterNeProd boundedDegreePolynomial.model 𝒰 fun m => (hp m).2
    obtain ⟨ξ, hξ⟩ := (a.k.conjInProof_10 _ K 𝒰 (fun m => Sum.elim (SiegelModularVarieties.F.totalDegreeEqAeval (co M) c₀ (p m).1) (SiegelModularVarieties.F.totalDegreeEqAeval ((S.C B.D).θ M) tagInProof_10 (p m).2))
      ((Algebraic.countable (Subfield.closure (Set.range κ)) ℂ).mono k5).to_subtype).1
    obtain ⟨q, a1, a2, a3⟩ := existsEventuallyOfForall hm hd (algebraicClosureLeMvPolynomial K) (fun m => (hp m).1) hT ev (hξ.comp Sum.inl)
    obtain ⟨q', b1Impl, b2Impl, b3Impl⟩ := existsEventuallyOfForall boundedDegreePolynomial.model hd' (algebraicClosureLeMvPolynomial K) (fun m => (hp m).2) hT' evalEqZero_5 (hξ.comp Sum.inr)
    rw [← Sum.elim_comp_inl_inr ξ, show ξ ∘ _ = _ from a3.symm, show ξ ∘ _ = _ from b3Impl.symm] at hξ
    have optionEquivLeftEqAeval_2 := (ev.and evalEqZero_5).mono fun m h => And.intro h.1.1 h.2.1
    obtain ⟨N, hN⟩ := degreeEqN D
    obtain ⟨N', hN'⟩ := degreeEqN D'
    refine ⟨(q, q'), ⟨⟨a1, b1Impl⟩, ?_⟩, fun k => ⟨⟨(hMapRingHomIdentity_2 k _ a1).1, b1Impl⟩, ?_⟩⟩ <;> rintro _ ⟨j, P, h1, h2, rfl⟩
    · have := evalIffFilter_3 hN id (t := fun _ => 1) (fun _ => K.one_mem) hξ optionEquivLeftEqAeval_2 a2 b2Impl h1 h2
      simp only [id, mul_one] at this
      exact this
    · have := evalIffFilter_3 hN' (π k) (finiteIndexInProof_31 k) hξ optionEquivLeftEqAeval_2 a2 b2Impl h1 fun m => algebraicClosureLeMvPolynomial K (h2 m)
      simp only [← (hMapRingHomIdentity_2 k _ a1).2, fun m => funext fun i => ((hMapRingHomIdentity_2 k _ (hp m).1).2 i).symm] at this
      exact this
end MixedShimura.MatrixSpanBoundCondition
