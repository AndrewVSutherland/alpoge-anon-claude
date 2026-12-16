import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.AlgebraicNumbersSearchProcedureData
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.TotalDegreeEqZero

namespace ExplicitAbelianVarieties

open ComputableConditionCondition GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField AlgebraicNumberSetting.PadicAlgClNormedFieldTheory

theorem IsomorphicImpl.trdegEqAlgebraicIndependent {K : snocLast} {A B : OverSpecGrpGaloisData K} (h : IsomorphicImpl A B) : dim A = dim B := by
  obtain ⟨f, -⟩ := h
  exact congrArg (fun x => (WithBot.unbotD 0 x).toNat) (IsHomeomorph.topologicalKrullDim_eq _
    (AlgebraicGeometry.Scheme.homeoOfIso ((CategoryTheory.Over.forget _).mapIso f)).isHomeomorph)

noncomputable def equations (g : ℕ) (x : SearchProcedureImpl) : AlgebraicNumbersCarrier :=
  (x.2.2.2.1, x.2.2.2.2.map (algebraMapIff (denseInProof g (16 * x.1.1)) x.1.2))

def factorialInProof_186 (g q d : ℕ) : ℕ := 9 * (q * q * (denseInProof_5 g q d).factorial)

variable [Primcodable AlgebraicNumbers]

private theorem submoduleLeZMod (field : ComputableAlgebraicNumbersCondition) {D H : ℕ → ℕ → ℕ} {q : ℕ → ℕ}
    (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) :
    ∃ R : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ → List AlgebraicNumbersCarrier, Computable R ∧ ∀ α δ n g, ∃ (ζ : AlgebraicNumbers) (k : ℕ) (L : List SearchProcedureImpl),
      k = factorialInProof_186 g (q n) (D n (q n)) ∧ IsPrimitiveRoot ζ (2 * denseInProof_2 g k ^ 2) ∧
      R (((α, δ), n), g) = (totalDegreeEqZero (fun x y => open Classical in decide ((classesTable_2 g x).SmoothHypersurfacesSubmoduleChart
        (classesTable_2 g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L).map (equations g) ∧
      (∀ x ∈ L, AlgebraicNumbersSearchProcedureData α δ ζ n g k (q n) (denseInProof_5 g (q n) (D n (q n))) x) ∧
      ∀ m (c : SpacePtsConditionCondition g k m), c.IsAdmissibleImpl ℚ⟮α⟯ n → c.AlgebraicNumbersFixedClassesPadic ℚ⟮α⟯ (2 * δ) → c.AlgebraicNumbersDistIdentityTable ℚ⟮α⟯ (3 * δ) →
        c.AtTopMeasureCondition ζ (q n) (denseInProof_5 g (q n) (D n (q n))) → c.MatrixDerivationCondition (H n k) →
          ∃ y, ((k, m), y) ∈ L ∧ classesTable_2 g ((k, m), y) = c := by
  classical
  have : ComputableAlgebraicNumbers.affineHeightIdeal.PrimcodableAlgebraicNumbersClass := ⟨field.1, field.2⟩
  obtain ⟨L, hL, l⟩ := injectiveNeZero_3 field (subalgebraMatrixField field)
  obtain ⟨Z, hZImpl, z⟩ := existsAlgebraicNumbersComputable_2 field
  have n : Computable fun x : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ => x.1.2 := ComputableAlgebraicNumbers.affineHeightIdeal.snd .fst
  have q' := hq.comp n
  have d := hD.comp n q'
  have r : Computable fun x : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ => denseInProof_5 x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul (computableGtMul_3 .snd q') d) (ComputableAlgebraicNumbers.affineHeightIdeal.mul (.const 8) d))
      (ComputableAlgebraicNumbers.affineHeightIdeal.mul d d)) (.const 1)
  have k : Computable fun x : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ => factorialInProof_186 x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    ComputableAlgebraicNumbers.affineHeightIdeal.mul (.const 9) (ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.mul q' q') (ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax r))
  have ζ := hZImpl.comp (ComputableAlgebraicNumbers.affineHeightIdeal.mul (.const 2) (ComputableAlgebraicNumbers.affineHeightIdeal.pow (computableGt_10 .snd k) (.const 2)))
  have c := hL.comp ((Computable.fst.pair (Computable.snd.pair (hH.comp n k))).pair (k.pair (ζ.pair (q'.pair r))))
  have T := (ComputableAlgebraicNumbers.affineHeightIdeal.computablePredGt computablePredGtClassesTable_3 (g := fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ) × SearchProcedureImpl × SearchProcedureImpl =>
    (((x.1.1.1.1, q x.1.1.2, D x.1.1.2 (q x.1.1.2)), x.1.2), x.2)) ((((ComputableAlgebraicNumbers.affineHeightIdeal.computableGt (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .fst))).pair
      ((q'.comp .fst).pair (d.comp .fst))).pair (ComputableAlgebraicNumbers.affineHeightIdeal.snd .fst)).pair .snd)).decide
  have x : Computable fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ) × SearchProcedureImpl => x.2.2.2.2 := ComputableAlgebraicNumbers.affineHeightIdeal.snd (ComputableAlgebraicNumbers.affineHeightIdeal.snd (ComputableAlgebraicNumbers.affineHeightIdeal.snd .snd))
  have e : Computable fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ) × SearchProcedureImpl => equations x.1.2 x.2 := (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt x).pair
    (computableGt_33 (computableGtMul_3 (ComputableAlgebraicNumbers.affineHeightIdeal.snd .fst) (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .snd))) (ComputableAlgebraicNumbers.affineHeightIdeal.snd (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .snd))
      (ComputableAlgebraicNumbers.affineHeightIdeal.snd x))
  refine ⟨_, computableGt_12 (computableGt_70 (T := fun (a : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ) x y => decide ((classesTable_2 a.2 x).SmoothHypersurfacesSubmoduleChart
    (classesTable_2 a.2 ((x.1.1, y.1.2), y.2)) ℚ⟮a.1.1.1⟯ (q a.1.2) (D a.1.2 (q a.1.2)))) T c) e, fun α δ n g =>
      ⟨_, _, _, rfl, z _ ?_, rfl, l _ _ _ _ _ _ _ _ _⟩⟩
  have := q₀ n
  unfold denseInProof_2 denseInProof factorialInProof_186
  positivity

theorem existsComputable_2 (field : ComputableAlgebraicNumbersCondition) {β : ℕ → ℕ} {D H : ℕ → ℕ → ℕ}
    {q : ℕ → ℕ} (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) (covers : ElimCondition_2 β)
    (sound : NumberFieldIsAdmissibleCondition) (complete : NumberFieldFinrankCondition_54 β D) (valuationBound_2 : NumberFieldFinrankCondition_51 β q H) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → AlgebraicNumbersNumberFieldCondition R b := by
  classical
  obtain ⟨R, hR, cardBound_2⟩ := submoduleLeZMod field hD hH hq q₀
  obtain ⟨N, hN, level⟩ := submoduleEqDep field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g), ComputableAlgebraicNumbers.affineHeightIdeal.computableGtFlatMap
    (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange (ComputableAlgebraicNumbers.affineHeightIdeal.add .snd (.const 1))) (h := fun (x : (AlgebraicNumbers × AlgebraicNumbers) × ℕ) g => R ((x.1, N x), g))
    (hR.comp (((ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .fst).pair (hN.comp .fst)).pair .snd)), fun b hb => ?_⟩
  have key (α δ : AlgebraicNumbers) [NumberField ℚ⟮α⟯] (deg : Module.finrank ℚ ℚ⟮α⟯ ≤ b) (m : δ ∈ ℚ⟮α⟯) (o : δ ≠ 0)
      (i : IsIntegral ℤ δ) (g : ℕ) (hg : g ≤ b) :
      (∀ x ∈ R (((α, δ), N ((α, δ), b)), g), ∃ A : OverSpecGrpGaloisData ℚ⟮α⟯, dim A = g ∧ AlgebraicNumbersFixedClassesPadic b δ A ∧ XIdentityGetCondition x A) ∧
      (∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, dim A = g → AlgebraicNumbersFixedClassesPadic b δ A → ∃ x ∈ R (((α, δ), N ((α, δ), b)), g), XIdentityGetCondition x A) ∧
      (R (((α, δ), N ((α, δ), b)), g)).Pairwise fun x y =>
        ∀ A B : OverSpecGrpGaloisData ℚ⟮α⟯, XIdentityGetCondition x A → XIdentityGetCondition y B → ¬ IsomorphicImpl A B := by
    obtain ⟨h₂, h₃, metricStrictBound, factorialBound⟩ := level α δ b
    replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
    obtain ⟨ζ, k, L, hk, root, e, pass, searchProcedure_3⟩ := cardBound_2 α δ (N ((α, δ), b)) g
    generalize N ((α, δ), b) = n at *
    obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : AlgebraicNumbers) = δ :=
      ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
    have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 2 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
    have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 3 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
    have nine : 9 ∣ k := hk ▸ dvd_mul_right _ _
    have above {A : OverSpecGrpGaloisData ℚ⟮α⟯} (good : AlgebraicNumbersFixedClassesPadic b ((x : ℚ⟮α⟯) : AlgebraicNumbers) A) : DimCondition_2 (β n) n A :=
      ⟨good.1.trans (hb _ h₃), fun w E l => ((iffAsIdealMulMemLeft x).1 good.2).1 w E
        (le_antisymm (natAbsIsNonarchimedean (E.e.comp (algebraMap ℚ⟮α⟯ AlgebraicNumbers)) (2 * x)) (two ▸ factorialBound _ E.e o l))⟩
    have dimKer (y) (hy : y ∈ L) : ∃ A : OverSpecGrpGaloisData ℚ⟮α⟯, dim A = g ∧ AlgebraicNumbersFixedClassesPadic b ((x : ℚ⟮α⟯) : AlgebraicNumbers) A ∧
        (classesTable_2 g y).DenMinpolyCondition A ∧ XIdentityGetCondition (equations g y) A := by
      have p := pass y hy
      obtain ⟨A, dim, hValidSmall, -⟩ := p.valid.existsDim
      exact ⟨A, dim, ⟨dim.trans_le hg, (iffAsIdealMulMemLeft x).2 ⟨(p.valid.abelianVarietyIff hValidSmall x).1 (two ▸ p.two),
        (p.valid.iffCoverInfinitePlace (p.exponent ▸ nine) (p.valid.goodCovers covers h₂ deg metricStrictBound (hg.trans (hb _ h₃)))
          hValidSmall x).1 (three ▸ p.three)⟩⟩, hValidSmall, coneInProof_13 p.length p.valid A hValidSmall⟩
    obtain ⟨sub, pair, cover⟩ := sublistEqTrue (fun x y => open Classical in decide ((classesTable_2 g x).SmoothHypersurfacesSubmoduleChart
      (classesTable_2 g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L
    rw [e]
    refine ⟨List.forall_mem_map.2 fun y hy => (dimKer y (sub.subset hy)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩,
      ?_, List.pairwise_map.2 (pair.imp_of_mem ?_)⟩
    · rintro A rfl good
      obtain ⟨p, p'⟩ := (iffAsIdealMulMemLeft x).1 good.2
      obtain ⟨m, c, valid, small, hValidSmall, f⟩ := valuationBound_2 _ n A k _ ζ h₂ deg metricStrictBound (above good)
        (by have := q₀ n; rw [hk, factorialInProof_186]; positivity) (Dvd.intro_left 9 hk.symm) root
      obtain ⟨y, hy, rfl⟩ := searchProcedure_3 m c valid (two ▸ (valid.abelianVarietyIff hValidSmall x).2 p) (three ▸
        (valid.iffCoverInfinitePlace nine (valid.goodCovers covers h₂ deg metricStrictBound (hg.trans (hb _ h₃))) hValidSmall x).2 p') f small
      obtain h | ⟨⟨⟨k', m'⟩, z⟩, hz, h⟩ := cover _ hy
      · exact ⟨_, List.mem_map_of_mem h, coneInProof_13 (pass _ hy).length valid A hValidSmall⟩
      · obtain ⟨B, -, -, d, p⟩ := dimKer _ (sub.subset hz)
        have u := pass _ (sub.subset hz)
        obtain rfl : k' = k := u.exponent
        exact ⟨_, List.mem_map_of_mem hz, p.originPoints
          (sound _ n n _ _ _ _ _ _ ζ _ _ A B valid u.valid f u.valuationBound_2 hValidSmall d (by simpa using h))⟩
    · rintro ⟨⟨k₁, m₁⟩, y⟩ ⟨⟨k₂, m₂⟩, z⟩ hy hz h A B p p' j
      obtain ⟨A', -, good, d, r⟩ := dimKer _ (sub.subset hy)
      obtain ⟨B', -, -, d', r'⟩ := dimKer _ (sub.subset hz)
      have u := pass _ (sub.subset hy)
      have v := pass _ (sub.subset hz)
      obtain rfl : k₁ = k := u.exponent
      obtain rfl : k₂ = k₁ := v.exponent
      exact (show ¬ _ by simpa using h) (complete _ n n n _ _ _ _ _ _ ζ _ _ A' B' deg metricStrictBound (hg.trans (hb _ h₃)) (above good)
        u.valid v.valid u.valuationBound_2 v.valuationBound_2 d d' (((p'.originPoints j).originPoints (r.isomorphicInProof_2 p)).isomorphicInProof_2 r'))
  refine ⟨fun α δ _ deg m o i => ⟨fun x hx => ?_, fun A good => ?_⟩, fun α δ _ deg m o i =>
    List.pairwise_flatMap.2 ⟨fun g hg => (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).2.2,
      List.pairwise_lt_range.imp_of_mem fun {g g'} hg hg' l x hx y hy A B p p' j => l.ne ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    exact ((key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx).imp fun _ h => h.2
  · obtain ⟨x, hx, p⟩ := (key α δ deg m o i _ good.1).2.1 A rfl good
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, p⟩
  · obtain ⟨A', rfl, -, r⟩ := (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx
    obtain ⟨B', rfl, -, r'⟩ := (key α δ deg m o i g' (Nat.lt_succ_iff.1 (List.mem_range.1 hg'))).1 y hy
    exact (r.isomorphicInProof_2 p).trdegEqAlgebraicIndependent.trans (j.trdegEqAlgebraicIndependent.trans (p'.isomorphicInProof_2 r').trdegEqAlgebraicIndependent)

end ExplicitAbelianVarieties
