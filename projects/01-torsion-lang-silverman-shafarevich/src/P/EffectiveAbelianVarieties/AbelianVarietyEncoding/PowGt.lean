import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AlgebraMapEqAeval
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.CoverForm
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.ExistsCastSubLtPowSelf
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.SystemEqDomain
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.DoubleCover
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.NeZeroNeZero

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory

theorem SpacePtsConditionCondition.DenMinpolyCondition.isomorphicInProof_2 {K : snocLast} {g k m : ℕ} {c : SpacePtsConditionCondition g k m} {A B : OverSpecGrpGaloisData K}
    (h : c.DenMinpolyCondition A) (h' : c.DenMinpolyCondition B) : IsomorphicImpl A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  isomorphicInProof a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem valuationBoundLink : NumberFieldIsAdmissibleCondition := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' valuationBound_2 hSetoid_3 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := valuationBound_2.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.systemEqDomain valuationBound_2 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.systemEqDomain hSetoid_3 he
  obtain ⟨U, u, u'⟩ := (link.coverGt v valuationBound_2.dvd t t').algebraMapEqAeval (by
    convert link.symm.coverGt v' valuationBound_2.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.originPoints (s.isomorphicInProof_2 s' u u')).originPoints (a.isomorphicInProof_2 a₀)).isomorphicInProof_2 b

theorem ComplexFactorialCondition.powGt_9 {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : ComplexFactorialCondition β H) :
    NumberFieldFinrankCondition_54 β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg metricStrictBound hg good v v' valuationBound_2 hSetoid_3 a b iso
  obtain ⟨e, -, -, he, -⟩ := valuationBound_2.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.systemEqDomain valuationBound_2 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.systemEqDomain hSetoid_3 he
  obtain ⟨χ, hχ⟩ := existsZModCarrier K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.mulIdentity_200 Y.cover hN map
  obtain ⟨T', E', sumIdentity_21, hEImpl⟩ := F'.mulIdentity_200 Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, qNeAeval⟩ := h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), metricStrictBound⟩ (fun w D lt => (a₀.isomorphicInProof_2 a).mapNsmulMapZero (good.2 w D lt)) B₀ F' χ E E' hχ hE hEImpl
    (s.lawInProof map form hχ) (s'.lawInProof map' sumIdentity_21 hχ)
    (((b.originPoints iso).originPoints (a₀.isomorphicInProof_2 a)).isomorphicInProof_2 b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (ComplexCarrier g) (ComplexCarrier g) S} (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p, ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.kernelCover s' hN hN' map map' form sumIdentity_21 linear conjugate hU
  have u' := s'.kernelCover s hN' hN map' map sumIdentity_21 form (swap linear) (fun γ => (swap (conjugate γ).symm).symm) hU'
  refine SpacePtsConditionCondition.neZeroNeZero v v' (((dvd_mul_right q q).mul_right _).trans valuationBound_2.dvd) t t' u u'
    (u.existsCastSubLtPowSelf hN map form sumIdentity_21 hE hEImpl.alternating hU small)
    (u'.existsCastSubLtPowSelf hN' map' sumIdentity_21 form hEImpl hE.alternating hU' ?_)
  convert qNeAeval.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear, transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end ExplicitAbelianVarieties
