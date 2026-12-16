import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.LocCondition
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.GSpanSingletonLeSpanSingleton
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.CanonicalHeights
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.InjEqOfEvalEqZeroOfNotIsUnitSub
import P.PureShimuraVarieties.AdelicGaloisAction.TransposeMulEquivFun
import P.PureShimuraVarieties.SiegelSets.Matrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices SplitTorusWeights
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open ChevalleyGroups.Decompositions (subMemSubmodule logBound_4)
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero)
open LT.A (valuationSubringArithmeticAction)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem isLocalRingIdentity_3 (w : SubringCountableCondition) (e : Loc p) : idealValuationSubring p e.W = IsLocalRing.maximalIdeal e.W := by
  obtain ⟨-, h, d⟩ := (w.2 p e).1
  exact (congrArg (fun a => Ideal.span {a}) (Subtype.ext e.hϖ.symm)).trans d.symm
theorem isSaturatedComapDistinct (w : SubringCountableCondition) (e : Loc p) : PrimeIsAdicCompleteIdealInjData p e.ι := by
  obtain ⟨-, P, -, -, -, -, r, -⟩ := w.2 p e
  have loc : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a u => by
    obtain ⟨y, hy⟩ := u.exists_right_inv
    have t : (a.1.1 : ℂ) * y = 1 := congrArg Subtype.val hy
    exact .of_mul_eq_one ⟨a.1⁻¹, show (a.1.1 : ℂ)⁻¹ ∈ e.w.V from (inv_eq_of_mul_eq_one_right t).symm ▸ y.2⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => left_ne_zero_of_mul_eq_one t (congrArg Subtype.val z)))
  refine ⟨e.v.hp.1, P.2, fun a => ?_, loc, fun x => (r x).imp fun a h u => ?_, fun a b h =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val h :))⟩
  · exact Ideal.mem_span_singleton.symm.trans ((SetLike.ext_iff.1 (isLocalRingIdentity_3 w e) a).trans (not_congr ⟨fun u => u.map e.ι, loc a⟩))
  · obtain ⟨y, hy⟩ := u.exists_right_inv
    have := (e.v.ν.map_mul _ _).symm.trans ((congrArg (fun z : e.w.V => e.v.ν z.1) hy).trans e.v.ν.map_one)
    exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.valuationLePow_2 _).1 y.2)).ne this
theorem impIsPrime (w : SubringCountableCondition) : IsAlgebraicLocCondition := ⟨fun _ h => (aIdentity_62 h).imp fun _ h p e o => h p _ _ _ (isSaturatedComapDistinct w e) o, fun p e o =>
  ⟨fun x k f => powDvdSub e.v.hp.1 (w.2 p e).2.1.1 (w.2 p e).2.2.2.1 (.id _) (isLocalRingIdentity_3 w e ▸ inferInstance : (idealValuationSubring p e.W).IsPrime) k x
    (by rw [f, sub_self]; exact dvd_zero _), fun _ _ _ => (isSaturatedComapDistinct w e).sqrtInProof_2 o, (isSaturatedComapDistinct w e).zeta (w.2 p e).2.2.2.1⟩⟩

theorem totalDegreeEqAeval (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) {g : FlipCondition n ℂ} (h : ∀ σ : valuationSubringArithmeticAction, g.map σ = g) : ∃ θ, idealEqFinrank θ = g := by
  choose θ t using fun i j => LT.A.aIdentity_6 a2 fun σ => congrFun₂ (h σ) i j
  exact ⟨of θ, Matrix.ext t⟩
theorem matrixSumApply_2 {L : LieLattice n} {g : FlipCondition n A} (τ : A →+* B) (i : Function.Injective τ) (h : PureShimura.L.MvPolynomialIsHomogeneousCondition L (g.map τ)) : PureShimura.L.MvPolynomialIsHomogeneousCondition L g := fun x => by
  have a : ∀ v, (ad L A v).map τ = ad L B (τ ∘ v) := fun v => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply]
  exact Matrix.map_injective i (show (g * _).map τ = (_ * g).map τ by rw [Matrix.map_mul, Matrix.map_mul, a, a, h, ringHomMapMulVecEq])
theorem comapIdentityCastHom (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) : MatrixValuationSubringCondition := fun D p v g g' y hy hp hm e fx gy hV => by
  have t : ∀ θ θ' : FlipCondition D.n ℚ, L.MvPolynomialIsHomogeneousCondition D.L (idealEqFinrank θ) → θ * θ' = 1 → idealEqFinrank θ *ᵥ comapIdentity y = comapIdentity y → D.Hom D θ ∧ algebraicIndependentEqZero θ y = y := fun θ θ' a b c => by
    have q : (θ.map (Rat.castHom ℝ)).map Complex.ofRealHom = idealEqFinrank θ := Matrix.ext fun _ _ => Complex.ofReal_ratCast _
    have f : algebraicIndependentEqZero θ y = y := funext fun i => Complex.ofReal_injective
      (congrFun ((L.comapIdentityEqOfReal _ y).trans ((congrArg (· *ᵥ comapIdentity y) q).trans c)) i)
    exact ⟨⟨matrixSumApply_2 (Rat.castHom ℂ) Rat.cast_injective a, fun x hx => R.connectedComponentInEqMulVecMem (g' := θ'.map (Rat.castHom ℝ))
      (matrixSumApply_2 Complex.ofRealHom Complex.ofReal_injective (q ▸ a)) ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (by
        rw [b]; exact Matrix.map_one _ (map_zero _) (map_one _))) (connectedComponentIn_subset _ _ hy) (Set.mem_of_eq_of_mem f hy)
      ((connectedComponentIn_eq hy).le hx)⟩, f⟩
  obtain ⟨θ', rfl⟩ := totalDegreeEqAeval a2 (g := g') fun σ => right_inv_eq_right_inv (A := g) (by
    rw [← fx σ, ← Matrix.map_mul, e]; exact Matrix.map_one _ (map_zero σ) (map_one σ)) e
  obtain ⟨θ, rfl⟩ := totalDegreeEqAeval a2 fx
  have e' : θ * θ' = 1 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((Matrix.map_mul (f := Rat.castHom ℂ)).trans
    (e.trans (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have c : (∏ s : Fin D.n × Fin D.n, (θ s.1 s.2).den * (θ' s.2 s.1).den).Coprime p :=
    .prod_left fun s _ => (denCoprime hp v.lt (hV _ _).1).mul_left (denCoprime hp v.lt (hV _ _).2)
  have totalDegreeIffEval : ∀ (q : ℚ) (d : ℕ), q.den ∣ d → (d * q).den = 1 := fun q d ⟨r, h⟩ => by
    rw [show d * q = (r * q.num : ℤ) by rw [h]; push_cast; rw [← q.mul_den_eq_num]; ring, Rat.den_intCast]
  have natDegreeBound := fun i j => Finset.dvd_prod_of_mem (fun s : Fin D.n × Fin D.n => (θ s.1 s.2).den * (θ' s.2 s.1).den)
    (Finset.mem_univ (i, j))
  exact ⟨θ, rfl, ⟨_, c, Finset.prod_pos fun _ _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), (t θ θ' hm e' gy).1, θ',
    (t θ' θ (hm.fderivIdentity e) (mul_eq_one_comm.1 e') (by rw [← gy, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, gy])).1,
    mul_eq_one_comm.1 e', e', fun i j => ⟨totalDegreeIffEval _ _ (dvd_of_mul_right_dvd (natDegreeBound i j)), totalDegreeIffEval _ _ (dvd_of_mul_left_dvd (natDegreeBound i j))⟩⟩, (t θ θ' hm e' gy).2⟩

theorem evalIdentityDistinct {P d : FlipCondition n A} (u : IsUnit P.det) (τ : A →+* A) (h : P⁻¹ * P.map τ * d.map τ = d * (P⁻¹ * P.map τ)) :
    (P * d * P⁻¹).map τ = P * d * P⁻¹ := by
  rw [Matrix.map_mul, Matrix.map_mul, evalIff_3 u, ← mul_nonsing_inv_cancel_left P (P.map τ * _) u, ← mul_assoc P⁻¹, h,
    ← mul_assoc, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (τ.map_det P ▸ u.map τ)]
theorem locSubtypeEq {τ : A →+* A} {P : FlipCondition n A} {x : MatrixMvPolynomialCondition n A} (h : P.map τ = P) (h' : ∀ i, τ (x i) = x i) (i) : τ ((P *ᵥ x) i) = (P *ᵥ x) i :=
  (congrFun (ringHomMapMulVecEq τ P x) i).symm.trans (by rw [h, show τ ∘ x = x from funext h'])
def mvPowerSeriesDegree (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem injectiveInProof_88 (e : Loc p) : Function.Injective (mvPowerSeriesDegree e) := fun _ _ h => Subtype.ext (Subtype.ext h)
theorem degreeEqPow (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (valuationSubringInProof_3 : IsAlgebraicLocCondition) : SubmoduleCardCondition_2 := fun D C g _ => by
  classical
  obtain ⟨-, u, al, -⟩ := g.derivationEqTop
  replace u := (isUnit_iff_isUnit_det _).1 u
  choose c hc using fun s : Fin D.n × Fin D.n => valuationSubringInProof_3.1 _ (al s.1 s.2)
  obtain ⟨c₀, h₀⟩ := valuationSubringInProof_3.1 g.P₀.det⁻¹ (mem_algebraicClosure_iff.1 (inv_mem (by
    rw [det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => mem_algebraicClosure_iff.2 (al _ _)))))
  refine ⟨∑ s, c s + c₀ + 2, by omega, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : FlipCondition D.n e.W, P.map (mvPowerSeriesDegree e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (injectiveInProof_88 _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (evalIff_3 v (mvPowerSeriesDegree e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.toRingHomSubtype = P := Matrix.ext fun i j => injectiveInProof_88 _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k hJImpl hx => ?_⟩
  choose z hz using fun i => (valuationSubringInProof_3.2 p e.toLoc (by omega)).1 _ k (locSubtypeEq f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := totalDegreeEqAeval a2 (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => evalIdentityDistinct u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact mvPolynomialEqInr.2 fun i j h => by simp [hJImpl σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show comapIdentity (isAdicCompleteIdeal (θ *ᵥ fun i => z i)) = idealEqFinrank θ *ᵥ fun i => z i from funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = mvPowerSeriesDegree e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, ringHomMapMulVecEq]
    by_cases h : i ∈ J <;> simp [h, mvPowerSeriesDegree]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨locSubtypeEq ((evalIff_3 v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]

end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
