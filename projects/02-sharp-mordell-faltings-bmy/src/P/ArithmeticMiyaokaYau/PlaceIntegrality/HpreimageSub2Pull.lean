import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace hpreimageSub_2

variable {F E : Type} [Field F] [Field E] [Algebra F AlgebraicClosureCarrier] [Algebra E AlgebraicClosureCarrier]

def pull (h : subalgebraInProof F ≤ subalgebraInProof E) (a : F) : E := Classical.choose (h (up a) ⟨a, rfl⟩)

lemma algebraMapIdentity_172 (h : subalgebraInProof F ≤ subalgebraInProof E) (a : F) :
    algebraMap E AlgebraicClosureCarrier (pull h a) = algebraMap F AlgebraicClosureCarrier a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def supIdentity (h : subalgebraInProof F ≤ subalgebraInProof E) : F →+* E where
  toFun := pull h
  map_one' := (algebraMap E AlgebraicClosureCarrier).injective (by rw [algebraMapIdentity_172, map_one, map_one])
  map_mul' a b := (algebraMap E AlgebraicClosureCarrier).injective <| by
    rw [algebraMapIdentity_172, map_mul, map_mul, algebraMapIdentity_172, algebraMapIdentity_172]
  map_zero' := (algebraMap E AlgebraicClosureCarrier).injective (by rw [algebraMapIdentity_172, map_zero, map_zero])
  map_add' a b := (algebraMap E AlgebraicClosureCarrier).injective <| by
    rw [algebraMapIdentity_172, map_add, map_add, algebraMapIdentity_172, algebraMapIdentity_172]

lemma algebraMapIdentity_67 (h : subalgebraInProof F ≤ subalgebraInProof E) (a : F) : algebraMap E AlgebraicClosureCarrier (supIdentity h a) = algebraMap F AlgebraicClosureCarrier a :=
  algebraMapIdentity_172 h a

end hpreimageSub_2

theorem hpreimageSub_2 : SmoothCurveFrameConditionCondition := by
  intro extInProof_5 smoothCurve_4 hPL finrankLog_3 hspanFinrank_4 hUp hTr hpreimageSub baseInProof_25 sumElimInProof_5 F _ _ C m hg hm
  obtain ⟨n, z, G, hG⟩ := hpreimageSub F C
  obtain ⟨K, _, _, _, _, j, P, hcongInProof_4, -, -, -, logHeightLeNum⟩ := baseInProof_25 F C n z G hG
  obtain ⟨X, s, N₀, b, rankOneInProof⟩ := hspanFinrank_4 F K n P
  obtain ⟨B, hB⟩ := hUp F K n P X s N₀ m b rankOneInProof hm
  have key : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E AlgebraicClosureCarrier]
      (C' : SmoothCurve E) (p : C'.X ⟶ C.X), (∀ a : F, up (algebraMap F E a) = up a) →
      IsPullbackSpecCondition p →
      ∃ j' : C'.field →+* K, (∀ y, P.RationalPointInProof E y ↔ y ∈ Set.range j') ∧
        InfinitePlaceMatrixCondition E (Set.range j') X m (finrank ℚ E * B) ∧
        ∀ h, EtaleCoordinatesPrimesCondition_2 C' m h ↔ InfinitePlaceMatrixCondition E (Set.range j') X m h := by
    intro E _ _ _ _ C' p hcomp hp
    obtain ⟨j', hL', hR'⟩ := sumElimInProof_5 F K C j hcongInProof_4 n P logHeightLeNum E C' p hcomp hp
    have hFE : ∀ y, P.RationalPointInProof F y → y ∈ Set.range j' := fun y hy =>
      (hR' y).1 (fun γ _ => hy γ (fun a => γ.commutes a))
    exact ⟨j', hR', hB E C' j' hL' hFE, fun h => hTr E K C' j' hL' X m h (hFE _ rankOneInProof.rat) hm⟩
  refine ⟨⟨finrank ℚ F * B, fun E _ _ _ C' p hp => ?_⟩, ?_⟩
  · have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    let ι : E →ₐ[F] AlgebraicClosureCarrier := IsAlgClosed.lift
    let _ : Algebra E AlgebraicClosureCarrier := ι.toRingHom.toAlgebra
    obtain ⟨j', -, hvol, hiff⟩ := key E C' p (fun a => ι.commutes a) hp
    have hd : (finrank F E : ℝ) * (finrank ℚ F * B) = finrank ℚ E * B := by
      rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
    rw [hd]
    exact (hiff _).2 hvol
  · obtain ⟨r, f, hLinearIndependentIdentity_4, hLinearIndependent_4⟩ : ∃ (r : ℕ) (f : Fin r → K), LinearIndependent AlgebraicClosureCarrier f ∧
        Submodule.span AlgebraicClosureCarrier (Set.range f) = X.R m 0 := by
      have : FiniteDimensional AlgebraicClosureCarrier (X.R m 0) := extInProof_5.ratFunc_5 AlgebraicClosureCarrier K _
      let bs := Module.finBasis AlgebraicClosureCarrier (X.R m 0)
      refine ⟨_, fun i => (bs i : K), bs.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
      have : Set.range (fun i => (bs i : K)) = (X.R m 0).subtype '' Set.range bs := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
    obtain ⟨A, hA⟩ := finrankLog_3 N₀ (m * N₀ ^ 2 + N₀) m r 1 one_pos le_rfl hm
    obtain ⟨Z, hZImpl⟩ := hA F K n P X s b f rankOneInProof hLinearIndependentIdentity_4 hLinearIndependent_4
    obtain ⟨E, _, _, _, hFE, hZE⟩ := (hPL.plain F).2.1 Z
    obtain ⟨T, -⟩ := hPL.ext E
    obtain ⟨γ, γ', hHR_5, -⟩ := hZImpl E hFE hZE T
    let _ : Algebra F E := (hpreimageSub_2.supIdentity hFE).toAlgebra
    have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    obtain ⟨⟨C', p, hp⟩, -⟩ := smoothCurve_4 F E C
    obtain ⟨j', hR', -, hiff⟩ := key E C' p (fun a => hpreimageSub_2.algebraMapIdentity_67 hFE a) hp
    have hsetImpl : {y | P.RationalPointInProof E y} = Set.range j' := Set.ext hR'
    rw [hsetImpl] at hHR_5
    obtain ⟨V, hV⟩ : ∃ V : ℝ, ∀ h ∈ normLeEval C m, V ≤ (finrank F E : ℝ) * h :=
      ⟨_, fun h hh => (hiff _).1 (hh E C' p hp) r f γ γ' hHR_5⟩
    have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
    refine ⟨V / finrank F E, fun h hh => ?_⟩
    rw [div_le_iff₀ hpos, mul_comm]
    exact hV h hh

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
