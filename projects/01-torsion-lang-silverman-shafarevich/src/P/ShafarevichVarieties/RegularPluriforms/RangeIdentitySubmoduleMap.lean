import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.FlatIntegralModels.OfFieldSubalgebra2
import P.ShafarevichVarieties.FlatIntegralModels.DetEqMatrix
import P.ShafarevichVarieties.EffectiveVarietyCounts.IsHomogeneousXPowEmpty
import P.ShafarevichVarieties.FlatIntegralModels.SMemEval

set_option autoImplicit false
namespace ProjectiveVarieties.B
open MvPolynomial hiding funext
open SpanBoundArithmeticActionCondition UniformBoundedness.ReductionModP.J
theorem rangeIdentitySubmoduleMap : RingsProductRootAdaptData → CharZeroDerivationCondition_7 → DerivationUniformBoundsCondition := by
  intro o ib N n d K R _ _ _ _ O π I x hO ir m smImpl rangeIdentity_3 V y D ⟨hV, un, v3, gLePow⟩ isHomogeneousIdentity
  obtain ⟨c, -, hc⟩ := o.modelCondition_2
  have fg : (Submodule.restrictScalars O (I.comap (map O.subtype)) ⊓ homogeneousSubmodule (Fin N) O (c (N + d))).FG := Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ I.comap (map O.subtype) ∧ f.IsHomogeneous (c (N + d)) := fun f => by
    rw [hG]
    rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨rk, on⟩ := (hc (N + d)).2 N n d 0 0 K O _ le_rfl m smImpl q G hO e
  obtain ⟨sc, st⟩ := o.cut N n d 0 0 K O _ hO m smImpl q G (fun j => (g1 j).1) rk on
  have nN : n + 1 ≤ N := ((o.bGt N n O _).2 smImpl).2.2 inferInstance
  have iffIdealMemSpanSingleton : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  obtain ⟨-, frameInProof_97, toExtInProof⟩ := ProjectiveVarieties.W.ContainsSpecialLinearModelCondition.isPrimeIdentity o.sat m
  obtain ⟨ψ, hψ, logHeightLeFinrank⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ f, aeval x (map O.subtype f) = eval₂ ψ x f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun f => eval₂_map _ _ _ f⟩
  have hd : ∀ j, (G j).IsHomogeneous (c (N + d)) := fun j => (g1 j).2
  have mvPolynomialInProof_10 : ∀ j, eval₂ ψ x (G j) = 0 := fun j => (logHeightLeFinrank _).symm.trans ((rangeIdentity_3.1 _ _ ((hd j).map _)).1 (g1 j).1)
  clear e hG fg rk on hc g1
  generalize c (N + d) = d' at hd
  simp only [logHeightLeFinrank] at v3 gLePow
  generalize I.comap (map O.subtype) = J at smImpl v3 gLePow st iffIdealMemSpanSingleton
  subst st
  have can : IsHomogeneousEvalCondition n 0 0 0 (gen G) fun _ _ => 1 := ((o.sat N O _).2.2.2.2.2.1 n 0 0 0 _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) O, fun k _ φ z z0 h => by
    obtain ⟨w, a, b⟩ := smImpl.smooth k φ z z0 h
    exact ⟨w, 1, a, b, one_ne_zero, fun _ _ => by simp⟩⟩
  have x0 : ∀ l, x l ≠ 0 := fun l z => toExtInProof l ((rangeIdentity_3.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans z))
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have bddSigmaLe : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, cardIdentityEqZero, logDetEqMax⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have z1Impl : ∀ l, z l l = 1 := fun l => (cardIdentityEqZero l l).trans (div_self (x0 l))
  have subringInProof_18 : ∀ l (f : AddSubmonoidSubmoduleCarrier N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← logDetEqMax, EqOnAdjoinAddMemCancelRightTheory.aevalEqPolynomial_2 ψ h, inv_pow, div_eq_inv_mul]
  have evalAlgebraMapInProof_6 : ∀ l j, eval₂ ψ (z l) (G j) = 0 := fun l j => by rw [subringInProof_18 l _ _ (hd j), mvPolynomialInProof_10, zero_div]
  have hvSurjective : ∀ l, ∀ f ∈ inrBound (gen G), eval₂ ψ (z l) f = 0 := fun l => (((o.sat N O _).2.2.2.1 R ψ (z l)).1.2 (((o.gen N O _ G).1 R ψ (z l)).1.2
    ⟨fun h => one_ne_zero ((z1Impl l).symm.trans (congrFun h l)), evalAlgebraMapInProof_6 l⟩)).2
  have specialisesElim : ∀ l, ∀ f ∈ inrBound (inrBound (gen G) ⊔ Ideal.span {C π}), ∃ t, eval₂ ψ (z l) f = algebraMap K R π * eval₂ ψ (z l) t := fun l f h => by
    obtain ⟨e, s⟩ := h l
    obtain ⟨j, jJ, _, ht, s⟩ := Submodule.mem_sup.1 s
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    have a := congrArg (eval₂ ψ (z l)) s
    rw [eval₂_add, hvSurjective l j jJ, zero_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, z1Impl, one_pow, one_mul, hψ, mul_comm] at a
    exact ⟨t, a.symm⟩
  generalize inrBound (inrBound (gen G) ⊔ Ideal.span {C π}) = P at v3 gLePow specialisesElim
  have evalIff_4 : ∀ l (f : AddSubmonoidSubmoduleCarrier N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [subringInProof_18 l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : AddSubmonoidSubmoduleCarrier N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (evalIff_4 l f k h).1).eq_of_not_lt (mt (evalIff_4 l f k h).2.1 a)
  have hVMembership : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (evalIff_4 l (X j) 1 (isHomogeneous_X _ j)).1
  have hEvalIdentity_26 : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (evalIff_4 (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have hm := (o.gen N O _ G).2.2.1 d' (N - (n + 1)) hd
  have chartImpl : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, z l j ∈ U) ∧
      U.valuation (eval₂ ψ (z l) (adjugateEqPerm G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l, hl⟩ := SpanBoundArithmeticActionCondition.factorialBound U x0
    simp only [← cardIdentityEqZero] at hl
    obtain ⟨φ, w, -, b, e⟩ := mvPolynomialEqT ψ h hl
    obtain ⟨S, ι, κ, -, u, r⟩ := o.hMap_18 N n 0 0 0 d' O U _ φ G _ l w hd can (Subtype.ext ((b l).trans (z1Impl l))) fun j => Subtype.ext ((e _).trans (evalAlgebraMapInProof_6 l j))
    exact ⟨l, S, ι, κ, hl, (congrArg U.valuation (e _)).symm.trans ((U.valuation_eq_one_iff _).1 u), r⟩
  have valuationBound_20 : ∀ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), adjugateEqPerm G ι κ ∉ P → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (evalInProof D u) ≤ V.valuation (evalInProof D fun k => z l (S k)) := fun l S ι κ a r u hu => SpanBoundArithmeticActionCondition.bound D fun i => by
    have k := evalMemM D ψ hEvalIdentity_26 (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (hVMembership l) (fun i => G (ι i)) κ (fun i => evalAlgebraMapInProof_6 l _) (v1 l _ _ (hm ι κ) a)
      (M := Submodule.span V (Set.range fun k => SpanBoundArithmeticActionCondition.natDegreeBound D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, z1Impl, show SpanBoundArithmeticActionCondition.natDegreeBound D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨f, g, s, b1Impl, b2Impl, b3Impl, e⟩ := gLePow _ (hu i)
    rw [e, ← div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← subringInProof_18 l f s b1Impl, ← subringInProof_18 l g s b2Impl]
    exact isHomogeneousEqEval D (a := ⟨_, (evalIff_4 l f s b1Impl).1⟩) (b := ⟨_, (evalIff_4 l g s b2Impl).1⟩) (valuationIff_24.1 (v1 l g s b2Impl b3Impl)).2.2 (k f) (k g)
  obtain ⟨l₀, S₀, ι₀, infinitePlaceInProof, -, u₀, r₀⟩ := chartImpl V hEvalIdentity_26
  have c₀ := valuationBound_20 l₀ S₀ ι₀ infinitePlaceInProof (fun h => ((evalIff_4 l₀ _ _ (hm ι₀ infinitePlaceInProof)).2.2 h).ne u₀) r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := matrixNeZero_21 D un.2.1 (fun h => ir.ne_zero (Subtype.ext h)) isHomogeneousIdentity.dual
  have ackBound_4 := nz u0 (c₀ u hu)
  refine ⟨_, ackBound_4, c₀, fun M g valuationLtOne le U hU => ?_⟩
  have hSat : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, ι, κ, hSmulMemIdentity_2, spanUniv_9, r⟩ := chartImpl U hSat
  refine ⟨fun k => z l (S k), fun k => hSmulMemIdentity_2 _, ?_⟩
  rw [one_mul]
  have hUniformBoundsEqBy : UniformBounds.subringInProof_4 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ IsHomogeneousXPowEmptyTheory.inlEqOne n) := by
    have := IsHomogeneousXPowEmptyTheory.isHomogeneousIdentity (IsHomogeneousXPowEmptyTheory.inlEqOne n) isHomogeneousIdentity
    rwa [show y ∘ IsHomogeneousXPowEmptyTheory.inlEqOne n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (adjugateEqPerm G ι κ)) = 1 →
      W.valuation g ≤ W.valuation (evalInProof D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← logDetEqMax] at e
    simp only [cardIdentityEqZero] at b ⊢
    exact (ib N n d' 0 M K O R _ Empty Unit ψ G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd (fun _ => ((o.gen N O _ G).1 R ψ x).1.2 ⟨bddSigmaLe, mvPolynomialInProof_10⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (rangeIdentity_3.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) hUniformBoundsEqBy
      (IsHomogeneousXPowEmptyTheory.valuationLtOne (IsHomogeneousXPowEmptyTheory.inlEqOne n) valuationLtOne) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  by_cases i : (algebraMap K R π)⁻¹ ∈ U
  · exact int U (elimBound_3 ir hU i) hSmulMemIdentity_2 spanUniv_9
  have hEvalIdentity_19 : ∀ f, eval₂ ψ (z l) f ∈ U := fun f => eval₂_mem (fun _ _ => hSat _) hSmulMemIdentity_2
  obtain ⟨δ0, -, hValuationIffSpanUniv⟩ := valuationIff_24.1 spanUniv_9
  have le' := valuationBound_20 l S ι κ (fun h => i (by
    obtain ⟨t, e⟩ := specialisesElim l _ h
    rw [show (algebraMap K R π)⁻¹ = eval₂ ψ (z l) t * (eval₂ ψ (z l) (adjugateEqPerm G ι κ))⁻¹ from inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, mul_inv_cancel₀ δ0])]
    exact mul_mem (hEvalIdentity_19 t) hValuationIffSpanUniv)) r _ fun k => hVMembership l₀ (S₀ k)
  have realInProof_37 := nz ackBound_4 le'
  have hPowLePowLeftIdentity := (valuationIffPow realInProof_37 M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨hDLeG, -, bG, -⟩ := (o.gen N O _ G).2.2.2 K O.subtype
  have submoduleMatrix_6 : inrBound (gen (toAffinePoint O.subtype G)) = I := by
    rw [hDLeG]
    exact le_antisymm (((o.sat N K _).2.2.1 I ((Ideal.map_mono (o.sat N O _).1).trans iffIdealMemSpanSingleton.le)).trans frameInProof_97.le) (iffIdealMemSpanSingleton.ge.trans ((o.sat N O _).2.2.2.2.2.2 K O.subtype).1)
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := EqOnAdjoinAddMemCancelRightTheory.mvPolynomialEqEval (top_le_iff.1 (rangeIdentity_3.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have sBImpl : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.hMap_38 N _ d' K R _ (toAffinePoint O.subtype G) x l (fun j => (hd j).map _) ((bG _).2 sc)
    ⟨bddSigmaLe, fun f k h => (SetLike.ext_iff.1 submoduleMatrix_6 f).trans (rangeIdentity_3.1 f k h)⟩ (x0 l)
  have powBoundInProof_14 := o.hMap_40 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have onePoint_3 : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (cardIdentityEqZero l j).symm⟩
  have hEvalIdentity_12 : eval₂ ψ (z l) (adjugateEqPerm G ι κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) onePoint_3
  obtain ⟨s, hs⟩ := idealEqLog _ hEvalIdentity_12 δ0 fun W a b => (valuationIffPow realInProof_37 M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (onePoint_3 j)) (valuationIff_24.2 ⟨δ0, a _ hEvalIdentity_12, b⟩))
  obtain ⟨k, hk⟩ := den ir (T := (eval₂Hom ψ (z l)).range) (fun t => ⟨C t, (eval₂_C _ _ _).trans (hψ t)⟩) (Set.range_subset_iff.2 fun j => ⟨X j, (eval₂_X _ _ _).trans (cardIdentityEqZero l j)⟩) hs
  obtain ⟨t, ht⟩ := SpanBoundArithmeticActionCondition.equivEqZero (T := Set.range (eval₂ ψ (z l))) un.1 un.2.1 (mul_mem (pow_mem (evalIff_4 l _ _ (hm ι κ)).1 s) hPowLePowLeftIdentity) (by
    rintro _ ⟨t, rfl⟩ h
    obtain ⟨f, a, b, e⟩ := hmgImpl ψ (z1Impl l) t
    rw [← e] at h ⊢
    obtain ⟨t', e'⟩ := specialisesElim l f ((evalIff_4 l f a b).2.1 h)
    exact ⟨_, ⟨t', rfl⟩, e'⟩) k hk
  rw [valuationIffPow realInProof_37 M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← ht, ← inv_pow]
  exact mul_mem (pow_mem hValuationIffSpanUniv s) (hEvalIdentity_19 t)
end ProjectiveVarieties.B
