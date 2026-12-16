import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.FlatIntegralModels.OfFieldSubalgebra2
import P.ShafarevichVarieties.FlatIntegralModels.DetEqMatrix
import P.ShafarevichVarieties.EffectiveVarietyCounts.IsHomogeneousXPowEmpty
import P.ShafarevichVarieties.FlatIntegralModels.IdealIsHomogeneous
import P.ShafarevichVarieties.FlatIntegralModels.Clear
import P.ShafarevichVarieties.FlatIntegralModels.All

set_option autoImplicit false
namespace ProjectiveVarieties.D
open MvPolynomial hiding funext
open IsLocalRing ProjectiveVarieties.B ProjectiveVarieties.B.SpanBoundArithmeticActionCondition UniformBoundedness.ReductionModP.J
theorem addBoundRangeIdentityMap : IdealIdentitySummandData → IsPrimeIsHomogeneousCondition → IsCompactDomainCondition → DerivationBirationalCaseCondition := by
  intro o addBound_2 pr N n d a b K _ _ O I m smImpl R _ _ x V y D rangeIdentity_3 ⟨hV, v3, gLePow⟩ isHomogeneousIdentity
  obtain ⟨-, -, toExtInProof, e₀, cn⟩ := addBound_2 N n d a b K O I m smImpl
  have nN : n + 1 ≤ N := ((o.bGt N n O _).2 smImpl).2.2 inferInstance
  have iffIdealMemSpanSingleton : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  have frameInProof_97 : inrBound I = I := le_antisymm (W.OverIndepCondition.isPrimeIffEval m).2 (submoduleMatrix_10.iLeInrBound I)
  obtain ⟨ψ, hψ, logHeightLeFinrank⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ (z : Fin N → R) f, aeval z (map O.subtype f) = eval₂ ψ z f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun z f => eval₂_map _ _ _ f⟩
  have hJImpl : ∀ f ∈ I.comap (map O.subtype), ∀ k, homogeneousComponent k f ∈ I.comap (map O.subtype) := fun f h k =>
    Ideal.mem_comap.2 (T2Impl.homogeneousComponentEqBind O.subtype k f ▸ ((o.bGt N n K I).1 d a b m).2.1 _ h k)
  have submoduleSubmoduleZMod : ∀ f ∈ I.comap (map O.subtype), ∀ k, f.IsHomogeneous k → eval₂ ψ x f = 0 := fun f h k q =>
    (logHeightLeFinrank x f).symm.trans ((rangeIdentity_3.1 _ k (q.map _)).1 h)
  have x0 : ∀ l, x l ≠ 0 := fun l z => toExtInProof l (submoduleMatrix_10.iLeInrBound _ (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2
    ((rangeIdentity_3.1 _ 1 ((isHomogeneous_X O l).map _)).2 (by rw [map_X, aeval_X, z])))))
  have zMemO_2 : ∀ c : K, algebraMap K R c ∈ V → c ∈ O := fun c h => hV.le h
  have can := W.submoduleInProof_24.isHomogeneousOneOneNeZero smImpl.smooth
  simp only [logHeightLeFinrank] at v3 gLePow
  generalize I.comap (map O.subtype) = J at v3 gLePow iffIdealMemSpanSingleton hJImpl submoduleSubmoduleZMod can cn
  have pPImpl : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) w, subringInProof_3 J (φ.comp (residue O)) w → ∀ f ∈ formallySmoothIsLocalRing J,
      eval₂ (φ.comp (residue O)) w f = 0 := fun k _ φ w h f q =>
    (eval₂_map _ _ _ f).symm.trans (((submoduleMatrix_10.subringIff_26 _ φ w).2 ((submoduleMatrix_10.subringIff_5 _ J φ w).2 h)).2 _ q)
  generalize formallySmoothIsLocalRing J = P at v3 gLePow cn pPImpl
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have bddSigmaLe : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, cardIdentityEqZero, logDetEqMax⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have z1Impl : ∀ l, z l l = 1 := fun l => (cardIdentityEqZero l l).trans (div_self (x0 l))
  have subringInProof_18 : ∀ l (f : AddSubmonoidSubmoduleCarrier N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← logDetEqMax, T2Impl.aevalEqPolynomial_2 ψ _ _ h, inv_pow, div_eq_inv_mul]
  have hvSurjective : ∀ l, ∀ f ∈ J, ∀ k, f.IsHomogeneous k → eval₂ ψ (z l) f = 0 := fun l f q k h => by rw [subringInProof_18 l _ _ h, submoduleSubmoduleZMod f q k h, zero_div]
  have evalIff_4 : ∀ l (f : AddSubmonoidSubmoduleCarrier N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [subringInProof_18 l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : AddSubmonoidSubmoduleCarrier N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (evalIff_4 l f k h).1).eq_of_not_lt (mt (evalIff_4 l f k h).2.1 a)
  have hVMembership : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (evalIff_4 l (X j) 1 (isHomogeneous_X _ j)).1
  have hEvalIdentity_26 : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (evalIff_4 (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have isDedekindDomainHeightOneSpectrum : ∀ l (w : R), ∃ (c : K) (f g : AddSubmonoidSubmoduleCarrier N O), V.valuation (eval₂ ψ (z l) f) = 1 ∧ V.valuation (eval₂ ψ (z l) g) = 1 ∧
      w = algebraMap K R c * (eval₂ ψ (z l) f / eval₂ ψ (z l) g) := fun l w => by
    obtain ⟨c, f, g, s, b1Impl, b2Impl, b3Impl, b4Impl, e⟩ := gLePow w
    exact ⟨c, f, g, v1 l f s b1Impl b3Impl, v1 l g s b2Impl b4Impl, by
      rw [subringInProof_18 l f s b1Impl, subringInProof_18 l g s b2Impl, div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← e]⟩
  have chartImpl : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (d' : ℕ) (F : Fin (N - (n + 1)) → AddSubmonoidSubmoduleCarrier N O)
      (κ : Fin (N - (n + 1)) → Fin N), (∀ j, F j ∈ J ∧ (F j).IsHomogeneous d') ∧ (∀ j, z l j ∈ U) ∧ U.valuation (eval₂ ψ (z l) (adjugateEqPerm F id κ)) = 1 ∧
        V.valuation (eval₂ ψ (z l) (adjugateEqPerm F id κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l₀, hl⟩ := SpanBoundArithmeticActionCondition.factorialBound U x0
    simp only [← cardIdentityEqZero] at hl
    obtain ⟨φ, w, -, b, e⟩ := mvPolynomialEqT ψ h hl
    obtain ⟨k, _, φ', x', n0, hx⟩ := pr N O (ResidueField U) ((residue U).comp φ) (residue U ∘ w) fun q => one_ne_zero
      (((residue U).map_one.symm.trans (congrArg (residue U) (Subtype.ext ((b l₀).trans (z1Impl l₀)).symm))).trans (congrFun q l₀))
    have un : ∀ (f : AddSubmonoidSubmoduleCarrier N O) s, f.IsHomogeneous s → eval₂ (φ'.comp (residue O)) x' f ≠ 0 → U.valuation (eval₂ ψ (z l₀) f) = 1 := fun f s q r => by
      rw [← e]
      exact (U.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 fun t => r (hx f s q ((eval₂_comp_left _ _ _ f).symm.trans t)))
    have on : ∀ f ∈ J, eval₂ (φ'.comp (residue O)) x' f = 0 := T2Impl.all hJImpl (P := RingHom.ker (eval₂Hom (φ'.comp (residue O)) x')) fun f q s r =>
      by_contra fun t => (valuationIff_24.1 (un f s r t)).1 (hvSurjective l₀ f q s r)
    obtain ⟨l, analyticAtInProof⟩ := Function.ne_iff.1 n0
    obtain ⟨d', F, S, κ, f1, f2, r⟩ := T2Impl.chartImpl o.hMap_18 o.gen _ hJImpl can x' l analyticAtInProof on
    have hm := (o.gen N O _ F).2.2.1 d' _ (fun j => (f1 j).2) id κ
    have u1 : U.valuation (z l₀ l) = 1 := by simpa only [eval₂_X] using un (X l) 1 (isHomogeneous_X _ l) (by rwa [eval₂_X])
    have zzImpl : z l = (z l₀ l)⁻¹ • z l₀ := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, cardIdentityEqZero, cardIdentityEqZero, cardIdentityEqZero, div_div_div_cancel_right₀ (x0 l₀)]
    refine ⟨l, S, d', F, κ, f1, fun j => ?_, ?_, v1 l _ _ hm fun q => f2 (pPImpl k φ' x' ⟨n0, on⟩ _ q), r⟩
    · rw [zzImpl]
      exact mul_mem (valuationIff_24.1 u1).2.2 (hl j)
    · rw [zzImpl, T2Impl.aevalEqPolynomial_2 ψ _ _ hm, map_mul, map_pow, map_inv₀, u1, un _ _ hm f2, inv_one, one_pow, one_mul]
  have valuationBound_20 : ∀ (l : Fin N) (S : Fin n → Fin N) (F : Fin (N - (n + 1)) → AddSubmonoidSubmoduleCarrier N O) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, eval₂ ψ (z l) (F j) = 0) →
      V.valuation (eval₂ ψ (z l) (adjugateEqPerm F id κ)) = 1 → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (evalInProof D u) ≤ V.valuation (evalInProof D fun k => z l (S k)) := fun l S F κ pairIdentity a r u hu => SpanBoundArithmeticActionCondition.bound D fun i => by
    have k := evalMemM D ψ hEvalIdentity_26 (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (hVMembership l) F κ pairIdentity a
      (M := Submodule.span V (Set.range fun k => SpanBoundArithmeticActionCondition.natDegreeBound D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, z1Impl, show SpanBoundArithmeticActionCondition.natDegreeBound D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨c, f, g, b1Impl, b2Impl, e⟩ := isDedekindDomainHeightOneSpectrum l (u i)
    have isAdicCompleteSpan : c ∈ O := zMemO_2 c (T2Impl.coeffEqSupport (u := eval₂ ψ (z l) f / eval₂ ψ (z l) g) (by rw [map_div₀, b1Impl, b2Impl, div_one]) (by rw [← e]; exact hu i))
    have k' := k (C ⟨c, isAdicCompleteSpan⟩ * f)
    rw [eval₂_mul, eval₂_C] at k'
    rw [e, ← mul_div_assoc, ← hψ ⟨c, isAdicCompleteSpan⟩]
    exact isHomogeneousEqEval D (a := ⟨_, mul_mem (hEvalIdentity_26 _) (valuationIff_24.1 b1Impl).2.1⟩) (b := ⟨_, (valuationIff_24.1 b2Impl).2.1⟩) (valuationIff_24.1 b2Impl).2.2 k' (k g)
  obtain ⟨l₀, S₀, d₀, F₀, infinitePlaceInProof, f₀, -, -, u₀, r₀⟩ := chartImpl V hEvalIdentity_26
  have c₀ := valuationBound_20 l₀ S₀ F₀ infinitePlaceInProof (fun j => hvSurjective _ _ (f₀ j).1 _ (f₀ j).2) u₀ r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := T2Impl.matrixNeZero_21 (V := V) D (fun w => by
    obtain ⟨c, f, g, b1Impl, b2Impl, e⟩ := isDedekindDomainHeightOneSpectrum l₀ w
    refine ⟨c, _, (V.valuation_le_one_iff _).1 ?_, e⟩
    rw [map_div₀, b1Impl, b2Impl, div_one]) isHomogeneousIdentity.dual
  have ackBound_4 := nz u0 (c₀ u hu)
  refine ⟨_, ackBound_4, c₀, fun M g valuationLtOne le U hU => ?_⟩
  have hSat : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, d', F, κ, f1, hSmulMemIdentity_2, spanUniv_9, hRangeEqZMod, r⟩ := chartImpl U hSat
  refine ⟨fun k => z l (S k), fun k => hSmulMemIdentity_2 _, ?_⟩
  rw [one_mul]
  have hUniformBoundsEqBy : UniformBounds.subringInProof_4 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ IsHomogeneousXPowEmptyTheory.inlEqOne n) := by
    have := IsHomogeneousXPowEmptyTheory.isHomogeneousIdentity (IsHomogeneousXPowEmptyTheory.inlEqOne n) isHomogeneousIdentity
    rwa [show y ∘ IsHomogeneousXPowEmptyTheory.inlEqOne n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (adjugateEqPerm F id κ)) = 1 →
      W.valuation g ≤ W.valuation (evalInProof D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← logDetEqMax] at e
    simp only [cardIdentityEqZero] at b ⊢
    exact (o.effectiveInProof_6 N n d' 0 M K O R _ Empty Unit ψ F Empty.elim _ Fin.elim0 (fun _ => x) _ g (fun j => (f1 j).2)
      (fun _ => ((o.gen N O _ F).1 R ψ x).1.2 ⟨bddSigmaLe, fun j => submoduleSubmoduleZMod _ (f1 j).1 _ (f1 j).2⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (rangeIdentity_3.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) hUniformBoundsEqBy
      (IsHomogeneousXPowEmptyTheory.valuationLtOne (IsHomogeneousXPowEmptyTheory.inlEqOne n) valuationLtOne) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => id) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  obtain ⟨δ0, -, hValuationIffSpanUniv⟩ := valuationIff_24.1 spanUniv_9
  have le' := valuationBound_20 l S F κ (fun j => hvSurjective _ _ (f1 j).1 _ (f1 j).2) hRangeEqZMod r _ fun k => hVMembership l₀ (S₀ k)
  have realInProof_37 := nz ackBound_4 le'
  have hPowLePowLeftIdentity := (valuationIffPow realInProof_37 M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨T, _, d₁, G, g1, g2⟩ := T2Impl.rangeEqTop O.subtype hJImpl
  have subgroupNormSq : FilterCondition (toAffinePoint O.subtype G) x := ⟨bddSigmaLe, fun f k h => (SetLike.ext_iff.1 (g2.trans ((congrArg inrBound iffIdealMemSpanSingleton).trans frameInProof_97)) f).trans (rangeIdentity_3.1 f k h)⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := EqOnAdjoinAddMemCancelRightTheory.mvPolynomialEqEval (top_le_iff.1 (rangeIdentity_3.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have sBImpl : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.hMap_38 N _ d₁ K R _ (toAffinePoint O.subtype G) x l (fun j => (g1 j).2.map _)
    (T2Impl.algebraMapLocalization o.gen o.adjoinEqTop_2 (fun j => (g1 j).2.map _) (T2Impl.overEqLift _ can g2) subgroupNormSq) subgroupNormSq (x0 l)
  have powBoundInProof_14 := o.hMap_40 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have onePoint_3 : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (cardIdentityEqZero l j).symm⟩
  have hEvalIdentity_12 : eval₂ ψ (z l) (adjugateEqPerm F id κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) onePoint_3
  obtain ⟨s, hs⟩ := idealEqLog _ hEvalIdentity_12 δ0 fun W a b => (valuationIffPow realInProof_37 M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (onePoint_3 j)) (valuationIff_24.2 ⟨δ0, a _ hEvalIdentity_12, b⟩))
  have sV := mul_mem (pow_mem (valuationIff_24.1 hRangeEqZMod).2.1 s) hPowLePowLeftIdentity
  rw [valuationIffPow realInProof_37 M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← inv_pow]
  refine mul_mem (pow_mem hValuationIffSpanUniv s) ?_
  rw [← funext (cardIdentityEqZero l), Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨t, ht⟩ := hs
  obtain ⟨f, k, fkImpl, e⟩ := hmgImpl (algebraMap K R) (z1Impl l) t
  have e1 : aeval (z l) (X l ^ e₀ * f) = aeval (z l) t := by rw [map_mul, map_pow, aeval_X, z1Impl, one_pow, one_mul, aeval_def, e, aeval_def]
  replace ht : aeval (z l) t = _ := ht
  have hIsHomogeneousXPowIdentity := (isHomogeneous_X_pow l e₀).mul fkImpl
  rw [← ht, ← e1] at sV ⊢
  generalize X l ^ e₀ * f = f' at sV hIsHomogeneousXPowIdentity ⊢
  have zeroMembership_2 : ∀ f ∈ I, f.IsHomogeneous (e₀ + k) → aeval (z l) f = 0 := fun f q h => by
    rw [← logDetEqMax, aeval_def, T2Impl.aevalEqPolynomial_2 _ _ _ h, ← aeval_def, (rangeIdentity_3.1 f _ h).1 q, mul_zero]
  by_cases q : f' ∈ I
  · rw [zeroMembership_2 f' q hIsHomogeneousXPowIdentity]
    exact zero_mem _
  obtain ⟨c, f₁, b1Impl, b2Impl, b3Impl⟩ := cn f' _ (Nat.le_add_right _ _) hIsHomogeneousXPowIdentity q
  have e2 := zeroMembership_2 _ b3Impl (hIsHomogeneousXPowIdentity.sub ((b1Impl.map _).C_mul c))
  rw [map_sub, map_mul, aeval_C, logHeightLeFinrank, sub_eq_zero] at e2
  rw [e2] at sV ⊢
  exact mul_mem (hU c (zMemO_2 c (T2Impl.coeffEqSupport (v1 l f₁ _ b1Impl b2Impl) sV))) (eval₂_mem (fun _ _ => hSat _) hSmulMemIdentity_2)
end ProjectiveVarieties.D
