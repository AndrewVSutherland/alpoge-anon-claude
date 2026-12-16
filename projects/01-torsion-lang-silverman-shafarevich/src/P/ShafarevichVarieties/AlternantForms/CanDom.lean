import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.AtPrimeLocalization
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing Matrix

namespace ProjectiveVarieties.SubgroupEquivSubCondition
variable {N n d a b e : ℕ} {A k E : Type} [CommRing A] [Field k] [Field E] {I I' : Ideal (AddSubmonoidSubmoduleCarrier N A)} {γ : singleIdentityLeD N n a A} {g : Matrix (Fin N) (Fin N) A}

theorem val {B C : Type} [CommRing B] [CommRing C] {f : A →+* B} (j : B →+* C) {x : Fin N → B} {w : Fin (n + 1) → Fin N → B} {c : B}
    (h : Val e γ f x w c) : Val e γ (j.comp f) (fun i => j (x i)) (fun i l => j (w i l)) (j c) := fun l S => by
  rw [← hom_eval₂, h l S, map_mul, map_mul, map_pow, map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun t _ => j.map_det _)

theorem on {ψ : A →+* k} (j : k →+* E) {z : Fin N → k} (h : subringInProof_3 I (j.comp ψ) fun i => j (z i)) : subringInProof_3 I ψ z :=
  ⟨fun u => h.1 (funext fun i => by rw [u]; exact map_zero j), fun f m => (map_eq_zero j).1 ((hom_eval₂ _ _ _ _).trans (h.2 f m))⟩

theorem degreeEqValuation {ψ : A →+* k} (j : k →+* E) {z t : Fin N → k} (h : t ∈ tangent I ψ z) : (fun i => j (t i)) ∈ tangent I (j.comp ψ) fun i => j (z i) := fun f m => by
  have := congrArg j (h f m)
  rw [map_sum, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, hom_eval₂]).trans this

section
variable [Algebra k E] [PerfectField k] (constantCoeffEqAdd : IdealInrBoundCondition) (aevalEqPolynomial : IntermediateFieldAdjoinCondition_3) (dom : PerfectFieldIdealCondition) {ρ : A →+* k} (hρ : Function.Surjective ρ)
  (can : IsHomogeneousEvalCondition n a b e I γ) (mod : IdealMvPolynomialCutMoveData n d a b I') {ψ : A →+* E} (hψ : (algebraMap k E).comp ρ = ψ) {x : Fin N → E}
  (o : subringInProof_3 I ψ x) (o' : subringInProof_3 I' ψ (g.map ψ *ᵥ x)) (ijImpl : ∀ t ∈ tangent I ψ x, g.map ψ *ᵥ t = 0 → t = 0)
  (hP : ∀ f, eval₂ ψ x f = 0 → ∃ h, eval₂ ψ x h ≠ 0 ∧ h * f ∈ I ⊔ (RingHom.ker ρ).map C)
include constantCoeffEqAdd aevalEqPolynomial dom hρ can mod hψ o o' ijImpl hP

theorem genIdentity (evalEqSuccAbove : IntermediateField.adjoin k (Set.range x) = ⊤) : ρ g.det ≠ 0 := by
  obtain ⟨u, c, li, sp, -⟩ := can.2 E ψ x o.1 o.2
  have ev : ∀ (z : Fin N → E) q, aeval z (MvPolynomial.map ρ q) = eval₂ ψ z q := fun z q => by rw [aeval_def, eval₂_map, hψ]
  have ex : ∀ i, ∃ D : Derivation k E E, ∀ l, D (x l) = u i l := fun i => aevalEqPolynomial N k E x (u i) evalEqSuccAbove fun f hf => by
    obtain ⟨f, rfl⟩ := map_surjective ρ hρ f
    rw [ev] at hf
    obtain ⟨h, h0, m⟩ := hP f hf
    obtain ⟨p, idealValuationSubring, q, idealSpan_2, s⟩ := Submodule.mem_sup.1 m
    have q0 : MvPolynomial.map ρ q = 0 := (MvPolynomial.ker_map ρ).ge idealSpan_2
    have s' : MvPolynomial.map ρ p = MvPolynomial.map ρ h * MvPolynomial.map ρ f := by rw [← map_mul, ← s, map_add, q0, add_zero]
    have t : ∀ j, eval₂ ψ x (pderiv j p) = eval₂ ψ x h * aeval x (pderiv j (MvPolynomial.map ρ f)) := fun j => by
      rw [← ev, ← pderiv_map, s', pderiv_mul, map_add, map_mul, map_mul, ev x f, hf, mul_zero, zero_add, ev]
    have z : ∑ j, eval₂ ψ x (pderiv j p) * u i j = 0 := sp.subset (Submodule.subset_span ⟨i, rfl⟩) p idealValuationSubring
    simp only [t, mul_assoc, ← Finset.mul_sum] at z
    exact (mul_eq_zero.1 z).resolve_left h0
  choose D hD using ex
  obtain ⟨P, pp, hP', lin⟩ := mod.integral k ρ
  obtain rfl : P = inrBound (I'.map (MvPolynomial.map ρ)) := Ideal.ext hP'
  obtain ⟨e', γ', aEqB_15⟩ := mod.canonical
  have S := constantCoeffEqAdd N k (I'.map (MvPolynomial.map ρ))
  have S' := (constantCoeffEqAdd N A I').2.2.2.2.2.2 k ρ
  have c2 := (S.2.2.2.2.2.1 n a b e' _).2 (S'.2.2.1 n a b e' γ' aEqB_15)
  have powBoundInProof := (S.2.2.2.1 E (algebraMap k E) _).1.2 ((S'.2.1 E (algebraMap k E) (g.map ψ *ᵥ x)).1.2 (by rw [hψ]; exact o'))
  have hψ' : ∀ r, ψ r = algebraMap k E (ρ r) := fun r => by rw [← hψ]; rfl
  have algebraMapIdentity_8 : (fun i j => D i ((g.map ψ *ᵥ x) j)) = (g.map ψ).mulVecLin ∘ u := funext fun i => funext fun j => by
    show D i (∑ l, ψ (g j l) * x l) = ∑ l, ψ (g j l) * u i l
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hψ', ← Algebra.smul_def, ← Algebra.smul_def, Derivation.map_smul, hD]
  intro z
  rw [RingHom.map_det] at z
  obtain ⟨v, v0, hvImpl⟩ := exists_vecMul_eq_zero_iff.2 z
  have m := dom N n k E _ (g.map ψ *ᵥ x) D pp (fun K _ φ y h => (c2.2 K φ y h.1 h.2).imp fun w ⟨_, h⟩ => ⟨h.1, h.2.1⟩) powBoundInProof.2
    (algebraMapIdentity_8 ▸ li.map (Submodule.disjoint_def.2 fun t m z => ijImpl t (sp.subset m) z)) (∑ i, C (v i) * X i) (by
      have : (algebraMap k E ∘ v) ᵥ* g.map ψ = 0 := funext fun j => by
        have := (algebraMap k E).map_vecMul (ρ.mapMatrix g) v j
        rw [hvImpl, Pi.zero_apply, map_zero] at this
        rw [← hψ]
        exact this.symm
      simp only [map_sum, map_mul, aeval_C, aeval_X]
      exact (dotProduct_mulVec (algebraMap k E ∘ v) _ x).trans (by rw [this, zero_dotProduct]))
  have analyticAtInProof := lin _ m (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _)
  exact v0 (funext fun i => by simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single i 1)) analyticAtInProof)

theorem aevalIdentity_2 : ρ g.det ≠ 0 := by
  obtain ⟨F, _, _, j, z, hj, rfl, evalEqSuccAbove⟩ := top (k := k) x
  obtain rfl : j.comp ((algebraMap k F).comp ρ) = ψ := by rw [← hψ, ← hj, RingHom.comp_assoc]
  refine genIdentity constantCoeffEqAdd aevalEqPolynomial dom hρ can mod rfl (on j o) (on j (by rw [valuationStrictBound]; exact o')) (fun t m u => ?_) (fun f u => ?_) evalEqSuccAbove
  · have := ijImpl _ (degreeEqValuation j m) (by
      rw [← valuationStrictBound, u]
      exact funext fun _ => map_zero _)
    exact funext fun i => (map_eq_zero j).1 (congrFun this i)
  · obtain ⟨h, h0, m⟩ := hP f (by rw [← hom_eval₂, u, map_zero])
    exact ⟨h, fun w => h0 (by rw [← hom_eval₂, w, map_zero]), m⟩

end

theorem rangeEqIdeal (constantCoeffEqAdd : IdealInrBoundCondition) (vb : MatrixValCondition_2) (aevalEqPolynomial : IntermediateFieldAdjoinCondition_3) (dom : PerfectFieldIdealCondition) (tendstoGtCoeff : ValuationSubringIdealCondition_6) {e' : ℕ} {L F : Type} [Field L] [Field F]
    {O : ValuationSubring L} [PerfectField (ResidueField O)] {V : ValuationSubring F} {I I' P : Ideal (AddSubmonoidSubmoduleCarrier N O)} {γ γ' : singleIdentityLeD N n a O}
    {g : Matrix (Fin N) (Fin N) O} {c₀ : O} (can : IsHomogeneousEvalCondition n a b e I γ) (aEqB_15 : IsHomogeneousEvalCondition n a b e' I' γ')
    (rel : SubringMulVecCondition e e' I I' γ γ' O.subtype (g.map O.subtype) c₀) (π : AddSubmonoidSubmoduleCarrier N O →+* V) (hAlgebraMapNeZero_2 : ∀ q ∈ I, π q = 0) (fl : ∀ u, π (C u) = 0 → u = 0)
    (isUnitInProof_122 : ∀ q, IsUnit (π q) ↔ q ∉ P) (endInProof_4 : (maximalIdeal O).map C ≤ P) {i₀ : Fin N} (memOfValuationLeOne : ∑ i, C (g i₀ i) * X i ∉ P)
    (red : ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal O).map C) : IsUnit c₀ ∧ (0 < a → IdealMvPolynomialCutMoveData n d a b I' → IsUnit g.det) := by
  obtain ⟨f, hf⟩ : ∃ f : O →+* V, f = π.comp C := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin N → V, x = fun i => π (X i) := ⟨_, rfl⟩
  have ev : ∀ q, eval₂ f x q = π q := fun q => by rw [hf, hx]; exact (map_mvPolynomial_eq_eval₂ π q).symm
  have subalgebraMatrixGt : ∀ u, f u = π (C u) := fun u => by rw [hf]; rfl
  have loc : IsLocalHom f := ⟨fun r u => by_contra fun w => (isUnitInProof_122 _).1 (subalgebraMatrixGt r ▸ u) (endInProof_4 (Ideal.mem_map_of_mem _ w))⟩
  have singleMembership : Function.Injective (V.subtype.comp f) :=
    V.subtype_injective.comp ((injective_iff_map_eq_zero f).2 fun u z => fl u (subalgebraMatrixGt u ▸ z))
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* F, φ.comp O.subtype = V.subtype.comp f :=
    ⟨IsFractionRing.lift singleMembership, RingHom.ext fun r => IsFractionRing.lift_algebraMap singleMembership r⟩
  have uy : IsUnit ((g.map f *ᵥ x) i₀) := by
    have := (isUnitInProof_122 _).2 memOfValuationLeOne
    rw [← ev, eval₂_sum] at this
    simp only [eval₂_mul, eval₂_C, eval₂_X] at this
    exact this
  have impMulDivCan : ∃ i, IsUnit (x i) := (exists_of_isUnit_sum (s := Finset.univ) (f := fun i => f (g i₀ i) * x i) uy).imp fun i h => isUnit_of_mul_isUnit_right h.2
  have valuationLtOne_9 : ∀ q ∈ I, eval₂ f x q = 0 := fun q m => (ev q).trans (hAlgebraMapNeZero_2 q m)
  have hEvalIdentity_62 : ∀ {K : Type} [Field K] (j : V →+* K) {J : Ideal (AddSubmonoidSubmoduleCarrier N O)} {z : Fin N → V}, (∃ i, IsUnit (z i)) → (∀ q ∈ J, eval₂ f z q = 0) →
      subringInProof_3 J (j.comp f) fun i => j (z i) := fun j J z ⟨i, u⟩ h =>
    ⟨fun w => (u.map j).ne_zero (congrFun w i), fun q m => by rw [← hom_eval₂, h q m, map_zero]⟩
  obtain ⟨w, c, v1, f1, f2, -⟩ := tendstoGtCoeff N n a b e O F V f I γ x can impMulDivCan valuationLtOne_9
  have R := rel F φ (fun i => V.subtype (x i)) fun i j => V.subtype (w i j)
  have idealIdentity : (g.map O.subtype).map φ = g.map (V.subtype.comp f) := by
    rw [← hφ]
    rfl
  rw [hφ, idealIdentity] at R
  simp only [← valuationStrictBound f V.subtype g] at R
  obtain ⟨r1, r2, addBound⟩ := R (hEvalIdentity_62 V.subtype impMulDivCan valuationLtOne_9) f1
  have valuationLePow_5 : ∀ q ∈ I', eval₂ f (g.map f *ᵥ x) q = 0 := fun q m =>
    V.subtype_injective ((hom_eval₂ q f V.subtype _).trans ((r1.2 q m).trans (map_zero V.subtype).symm))
  obtain ⟨w', c', v2, f3Impl, f4, la⟩ := tendstoGtCoeff N n a b e' O F V f I' γ' _ aEqB_15 ⟨i₀, uy⟩ valuationLePow_5
  choose M hM using fun i => la (g.map f *ᵥ w i) (r2.2.subset (Submodule.subset_span ⟨i, rfl⟩))
  have hj : ∀ {K : Type} [Field K] (j : V →+* K) i, (fun l => j ((g.map f *ᵥ w i) l)) = ∑ s, (j.mapMatrix (Matrix.of M)) i s • fun l => j (w' s l) :=
    fun j i => funext fun l => by
      rw [hM, Finset.sum_apply, Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun s _ => map_mul j _ _
  have B := vb N n a e' O F γ' (V.subtype.comp f) (fun i => V.subtype ((g.map f *ᵥ x) i)) fun i l => V.subtype (w' i l)
  have v3 := addBound _ (val V.subtype v1)
  rw [(funext (hj V.subtype) : (fun i l => V.subtype ((g.map f *ᵥ w i) l)) = _)] at v3
  have q := B.2.1 r1.1 f3Impl.1 _ _ ((B.1 _ _).1 v3) (val V.subtype v2)
  rw [show φ c₀ = V.subtype (f c₀) from RingHom.congr_fun hφ c₀, ← RingHom.map_det, ← map_pow, ← map_mul, ← map_mul] at q
  have un : IsUnit (f c₀ * c * (Matrix.of M).det ^ a) := V.subtype_injective q ▸ c'.isUnit
  refine ⟨(isUnit_map_iff f _).1 (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left un)), fun a0 mod => ?_⟩
  have matrixInProof_35 := ((isUnit_pow_iff a0.ne').1 (isUnit_of_mul_isUnit_right un)).map (residue V)
  rw [RingHom.map_det] at matrixInProof_35
  letI := (ResidueField.map f).toAlgebra
  have zMod_7 : ∀ q, eval₂ ((residue V).comp f) (fun i => residue V (x i)) q ≠ 0 ↔ q ∉ P := fun q => by
    rw [← hom_eval₂, ev, residue_ne_zero_iff_isUnit, isUnitInProof_122]
  refine (residue_ne_zero_iff_isUnit _).1 (aevalIdentity_2 constantCoeffEqAdd aevalEqPolynomial dom residue_surjective can mod (ResidueField.map_comp_residue f) (hEvalIdentity_62 (residue V) impMulDivCan valuationLtOne_9)
    (by rw [← valuationStrictBound f (residue V) g x]; exact hEvalIdentity_62 (residue V) ⟨i₀, uy⟩ valuationLePow_5) (fun t m => inj f4.1 matrixInProof_35.ne_zero (fun i => ?_) t (f2.2.superset m)) fun p z => ?_)
  · exact (valuationStrictBound f (residue V) g (w i)).symm.trans (hj (residue V) i)
  · obtain ⟨h, h0, m⟩ := red p (by_contra fun w => (zMod_7 p).2 w z)
    exact ⟨h, (zMod_7 h).2 h0, by rw [ker_residue]; exact m⟩

end ProjectiveVarieties.SubgroupEquivSubCondition

namespace ProjectiveVarieties

theorem domCanMap : SmoothHypersurfacesSatGenFlowData → MatrixValCondition_2 → IntermediateFieldAdjoinCondition_3 → PerfectFieldIdealCondition → ValuationSubringIdealCondition_6 → ValuationSubringPerfectField_2 := by
  intro K vb aevalEqPolynomial dom tendstoGtCoeff N n d a b e e' L _ O _ I I' γ γ' g c₀ can aEqB_15 algebraMapInProof_7 ⟨i₀, j₀, un⟩ rel
  obtain ⟨Q, P, hPowEqDvdPowSelf, pPImpl, hPowIdentity_317, MvPolynomialIccCondition, fl, endInProof_4, memOfValuationLeOne, red⟩ := algebraMapInProof_7 (g i₀) ⟨j₀, un⟩
  obtain ⟨V, π, hAlgebraMapNeZero_2, isUnitInProof_122⟩ := SubgroupEquivSubCondition.surjectiveIffValuation MvPolynomialIccCondition
  have h := fun m : O.valuation c₀ ≤ 1 => SubgroupEquivSubCondition.rangeEqIdeal (d := d) (c₀ := ⟨c₀, (O.valuation_le_one_iff _).1 m⟩) K.sat vb aevalEqPolynomial dom tendstoGtCoeff can aEqB_15 rel π
    (fun q u => (hAlgebraMapNeZero_2 q).2 (hPowIdentity_317 u)) (fun u z => fl u ((hAlgebraMapNeZero_2 _).1 z)) isUnitInProof_122 endInProof_4 memOfValuationLeOne red
  exact ⟨le_of_not_gt fun l => l.ne ((O.valuation_eq_one_iff _).1 (h l.le).1), fun a0 v => (h v.le).2 a0⟩

end ProjectiveVarieties
