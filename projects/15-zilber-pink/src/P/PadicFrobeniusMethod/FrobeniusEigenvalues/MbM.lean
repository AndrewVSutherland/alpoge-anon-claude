import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PadNat

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Finset Dt PureShimura.L Complex
open matrixInProof_3 (Frame EtaleCoordinates Over DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open PadicFrobenius (padicAlgCl MatrixLiftCondition subringInProof_4)

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D C p) {R : Type} [CommRing R] {M M' M'' d : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ}
abbrev ofRealIdentity (x : R →+* e.w.V) : R →+* ℂ := e.w.V.subtype.comp x
abbrev mvPolynomialPolynomial_3 : ℂ →+* ℂ := e.v.σ.toRingHom
def TwoFamGenSymData (k : FlipCondition e.s.N ℂ) : Prop := filterPadicAlgCl e.s.w k ∧ ValuationSubringValuationCondition e.v k ∧ ∃ k', ValuationSubringValuationCondition e.v k' ∧ k' * k = 1
def artinLSeries (a : EtaleCoordinates e.w C e.s M) (x : a.R →+* e.w.V) : FlipCondition e.s.m ℂ := (of fun i j => a.A i (e.s.low j).1).map (ofRealIdentity e x)
def MatrixSuccCondition (a : EtaleCoordinates e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R) : FlipCondition e.s.m ℂ := (of fun i j => a.d i (f j)).map (ofRealIdentity e x)
structure NumberFieldFinrankCondition_4 (a : EtaleCoordinates e.w C e.s M) (b : EtaleCoordinates e.w C e.s M') (x : a.R →+* e.w.V) (η : b.R →+* a.R) (k : FlipCondition e.s.N ℂ) : Prop where
  valuationLtOne : TwoFamGenSymData e k
  evalInProof : MatrixSuccCondition e a x (fun j => η (b.t j)) * artinLSeries e b (x.comp η) = artinLSeries e a x * (detEqFromCols e.s.low k)ᵀ
  fr : ∀ ξ G G', e.ι.comp ξ = x → MatrixLiftCondition e a e.toRingHomSubtype ξ G → MatrixLiftCondition e b e.toRingHomSubtype (ξ.comp η) G' →
    G'.map (ofRealIdentity e e.ι) * k = k.map (mvPolynomialPolynomial_3 e) * G.map (ofRealIdentity e e.ι)
variable {e} {a : EtaleCoordinates e.w C e.s M} {b : EtaleCoordinates e.w C e.s M'} {c : EtaleCoordinates e.w C e.s M''} {x : a.R →+* e.w.V} {η : b.R →+* a.R}
  {k k' : FlipCondition e.s.N ℂ} {E E' : subringInProof_4 e} {α : FlipCondition D.n ℚ}
theorem TwoFamGenSymData.mul (h : TwoFamGenSymData e k) (h' : TwoFamGenSymData e k') : TwoFamGenSymData e (k * k') :=
  let ⟨u, i, l⟩ := h.2.2; let ⟨u', i', l'⟩ := h'.2.2
  ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, u' * u, i'.mul i, by rw [mul_assoc, ← mul_assoc u, l, one_mul, l']⟩
theorem TwoFamGenSymData.fderivIdentity (h : TwoFamGenSymData e k) : ∃ u, TwoFamGenSymData e u ∧ u * k = 1 :=
  let ⟨u, i, l⟩ := h.2.2; ⟨u, ⟨h.1.fderivIdentity l, i, k, h.2.1, mul_eq_one_comm.1 l⟩, l⟩
theorem TwoFamGenSymData.mulEqDiagonal_2 (h : TwoFamGenSymData e k) {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // e.s.w a = j}) (l : ℂ) (z : κ → ℂ)
    (z0 : z ≠ 0) (s : detEqFromCols q k *ᵥ z = l • z) : e.v.ν l = 1 :=
  let ⟨u, g, i⟩ := h.fderivIdentity
  ValuationSubringValuationCondition.mvPolynomialIdentity (U := detEqFromCols q k) (U' := detEqFromCols q u) (fun _ _ => h.2.1 _ _) (fun _ _ => g.2.1 _ _)
    (by rw [← fromBlocksIdentity_2 q g.1 h.1, i, matrixInProof_278]) z0 s
theorem exceptionalInl (x : R →+* e.w.V) {g : FlipCondition e.s.N R} (u : IsUnit g) (f : filterPadicAlgCl e.s.w (g.map (ofRealIdentity e x))) : TwoFamGenSymData e (g.map (ofRealIdentity e x)) :=
  let ⟨g', i⟩ := u.exists_left_inv
  ⟨f, fun _ _ => (e.valuationLePow_2 _).1 (x _).2, g'.map (ofRealIdentity e x), fun _ _ => (e.valuationLePow_2 _).1 (x _).2,
    Matrix.map_mul.symm.trans (i ▸ Matrix.map_one _ (map_zero _) (map_one _))⟩
theorem yMembership_13 (o : a.subringInProof_3 x y E) : y ∈ D.X := (a.fr x y E o).1.choose_spec.1
theorem adjoinIff : algebraicIndependentEqZero (D' := D) 1 y = y := (congrArg (· *ᵥ y) matrixEqOne).trans (one_mulVec y)
theorem subgroupEquivEqBinaryPolynomial (o : a.subringInProof_3 x y E) : a.subringInProof_3 x (algebraicIndependentEqZero (D' := D) 1 y) E := (congrArg (a.subringInProof_3 x · E) adjoinIff).mpr o
theorem botLtIdentity (h : 0 < d) : DenEqvCondition D D d 1 :=
  have o : D.Hom D 1 := ⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y h => (congrArg (· ∈ D.X) adjoinIff).mpr h⟩
  ⟨h, o, 1, o, mul_one _, mul_one _, fun i j => by constructor <;> simp only [one_apply] <;> split_ifs <;> simp⟩
theorem singleIdentity_4 : idealEqFinrank (1 : FlipCondition D.n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem isUnitGtDet {f : Fin e.s.m → a.R} {z : b.R →+* e.w.V} {B : FlipCondition e.s.m ℂ} (h : MatrixSuccCondition e a x f * artinLSeries e b z = artinLSeries e a x * Bᵀ)
    (l : 1 ≤ e.v.ν B.det) : IsUnit (x (of fun i j => a.d i (f j)).det) := by
  have := congrArg (fun A => e.v.ν A.det) h
  simp only [det_mul, map_mul, det_transpose, MatrixSuccCondition, artinLSeries, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact (isUnitIff_6 e).2 ((one_le_mul_of_one_le_of_one_le ((isUnitIff_6 e).1 (a.flipCondition.map x)) l).trans (this.ge.trans
    (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuationLePow_2 _).1 (z _).2))))
variable (H : filterInProof_5 e)
include H
theorem canonicalHeights_5 (m : a ∈ e.𝒜 M) (ξ : a.R →+* e.W) : ∃ G, MatrixLiftCondition e a e.toRingHomSubtype ξ G :=
  let ⟨φ, f⟩ := (H.ok M a m).1; let ⟨G, u⟩ := H.fb M a m φ f ξ; ⟨G, φ, f, u⟩
theorem submoduleEqM (m : 3 ∣ M) (o : a.subringInProof_3 x y E) (o' : a.subringInProof_3 x y E') : E' = E := by
  obtain ⟨γ, g, s, t⟩ := ((a.fr x y E o).2.2 y E').1 o'
  have w : D.submoduleSubmodule ⊥ y = {y} := Set.ext fun z => ⟨fun h => sub_eq_zero.1 ((submoduleIff (W := ⊥)).2 (fun _ h =>
    (congrArg isAdicCompleteIdeal h).trans (funext fun _ => Rat.cast_zero)) h.2), fun h => (congrArg (· ∈ D.submoduleSubmodule ⊥ y) h).mpr (TorCondition.yMemSubmoduleSubmodule (yMembership_13 o))⟩
  have := (H.c2 D ⊥ y γ ((Subgroup.closure_mono fun _ h => And.intro h.1 fun i j =>
    (Int.natCast_dvd_natCast.2 m).trans (h.2 i j) : D.subMembership M ≤ D.subMembership 3) g)
    ⟨TorCondition.submoduleMemBot (yMembership_13 o), fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, ← s])).2
  have k : algebraMapIffMul γ = 1 := ext_of_mulVec_single fun i => (this _ (cenIff.2 fun x h => by
    rw [show x = 0 from h, valueEqZero, zero_mulVec])).trans (one_mulVec _).symm
  rw [← t, show γ.1.map (Int.cast : ℤ → ℂ) = idealEqFinrank (algebraMapIffMul γ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, k, singleIdentity_4,
    Matrix.mul_one]
theorem finiteDimensionalNeIsIntegral (measureInProof_2 : a ∈ e.𝒜 M) (submoduleInProof_8 : b ∈ e.𝒜 M') (m : 3 ∣ M) (m' : 3 ∣ M') (cd : d.Coprime p) (hk : DenEqvCondition D D d α)
    {g : GL (Fin e.s.N) a.R} (h : Over a b η g α) (o : a.subringInProof_3 x y E) (o' : b.subringInProof_3 (x.comp η) (algebraicIndependentEqZero α y) E') :
    ∃ k, NumberFieldFinrankCondition_4 e a b x η k ∧ E' * idealEqFinrank α = k * E := by
  have fl : filterPadicAlgCl e.s.w g.1 := h.2.1
  refine ⟨g.1.map (ofRealIdentity e x), ⟨exceptionalInl x g.isUnit (fl.map (map_zero _)), Matrix.ext fun i j => ?_, ?_⟩, ?_⟩
  · have u : ad e.s.L a.R (g.1 *ᵥ a.A i - ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) = g.1.map (-a.d i) * g⁻¹.1 := by
      rw [Units.eq_mul_inv_iff_mul_eq, subIdentity, sub_mul, ← h.1 i, ← h.2.2.1, one_smul, sub_add_cancel_right]; rfl
    have v : ∀ z, ad e.s.L ℂ (ofRealIdentity e x ∘ z) = (ad e.s.L a.R z).map (ofRealIdentity e x) := fun z => Matrix.ext fun i j => by
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
    have := valueEqZero_597 (a.fr x y E o).2.1 (yMembership_13 o) ((congrArg (filterPadicAlgCl e.s.w) ((v _).trans (congrArg (Matrix.map · (ofRealIdentity e x)) u))).mpr
      (((fl.map (map_zero _)).mul (fl.fderivIdentity g.inv_mul)).map (map_zero _))) (e.s.low j).2
    rw [Function.comp_apply, Pi.sub_apply, ← congrFun (consIdentity e.s.low fl fun c l => absurd l (Fin.not_lt_zero _)) j, map_sub,
      sub_eq_zero] at this
    simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  · rintro ξ G _ rfl u ⟨φ, f, Y', t', rfl⟩
    obtain ⟨φ', f', s, w⟩ := e.matrixInProof_50.nat M M' a measureInProof_2 b submoduleInProof_8 η g α d cd hk h φ f
    obtain ⟨Y, t, rfl⟩ := (H.ok M a measureInProof_2).2 φ' f' ξ G u
    have z := H.nat M M' a measureInProof_2 b submoduleInProof_8 φ' φ η g.1 f' f h.1 _ _ Y Y' t
      ((congrArg (fun q => PadicFrobenius.PrimrecPrimrecRelCondition e.H (e.subMemSubmodule b φ) (pW e) (ξ.comp q) (e.toRingHomSubtype.comp (ξ.comp η)) Y') s).mpr t')
    have w' : (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (ξ.comp φ') * (e.Φ a φ').map ξ :=
      (Matrix.map_mul (L := (e.Φ b φ).map η) (M := g.1) (f := ξ)).symm.trans ((congrArg (Matrix.map · ξ) w).trans
        (Matrix.map_mul (L := g.1.map φ') (M := e.Φ a φ') (f := ξ)))
    have r : Y' * (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (e.toRingHomSubtype.comp ξ) * (Y * (e.Φ a φ').map ξ) := by
      rw [mul_assoc, w', ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) z
    replace r := congrArg (ofRealIdentity e e.ι).mapMatrix r
    rw [map_mul, map_mul _ (g.1.map _)] at r
    exact r.trans (congrArg (· * _) (Matrix.ext fun i j => e.hK.1 (ξ (g.1 i j))))
  · obtain ⟨E₁, E₂, u, u', w⟩ := h.2.2.2 x y E o
    rw [submoduleEqM H m o u, submoduleEqM H m' o' u', Nat.cast_one, one_smul] at w
    exact w
theorem NumberFieldFinrankCondition_4.comp (submoduleInProof_8 : b ∈ e.𝒜 M') {θ : c.R →+* b.R} (h : NumberFieldFinrankCondition_4 e a b x η k) (h' : NumberFieldFinrankCondition_4 e b c (x.comp η) θ k') :
    NumberFieldFinrankCondition_4 e a c x (η.comp θ) (k' * k) := by
  refine ⟨h'.valuationLtOne.mul h.valuationLtOne, ?_, fun ξ G G' s u u' => ?_⟩
  · rw [fromBlocksIdentity_2 _ h'.valuationLtOne.1 h.valuationLtOne.1, transpose_mul, ← mul_assoc, ← h.evalInProof, mul_assoc, ← h'.evalInProof, ← mul_assoc]
    refine congrArg (· * _) (Matrix.ext fun i j => (congrArg (ofRealIdentity e x) (differentialEqAevalAeval (H.valuationEqMinpoly p _ _ b.t ⟨b.aevalMemSubmodule_2, b.tendstoGtCompletion⟩ b.etaleLam) b.dt a.aevalMemSubmodule_2
      a.tendstoGtCompletion.toIsHausdorff η (a.d i) (θ (c.t j)))).trans ?_)
    simp only [map_sum, map_mul]
    rfl
  · obtain ⟨G₁, u₁⟩ := canonicalHeights_5 H submoduleInProof_8 (ξ.comp η)
    rw [← mul_assoc, h'.fr _ G₁ G' (s ▸ rfl) u₁ u', mul_assoc, h.fr ξ G G₁ s u u₁, Matrix.map_mul, mul_assoc]
theorem starIdentity {b b' : EtaleCoordinates e.w C e.s 3} (submoduleInProof_8 : b ∈ e.𝒜 3) (mb' : b' ∈ e.𝒜 3) (cd : d.Coprime p) (hk : DenEqvCondition D D d α)
    {x : b.R →+* e.w.V} {x' : b'.R →+* e.w.V} (o : b.subringInProof_3 x y E) (o' : b'.subringInProof_3 x' (algebraicIndependentEqZero α y) E') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z η η' k k',
      RingHom.comp z η = x ∧ RingHom.comp z η' = x' ∧ NumberFieldFinrankCondition_4 e a b z η k ∧ NumberFieldFinrankCondition_4 e a b' z η' (k' * k) ∧ TwoFamGenSymData e k' ∧ E' * idealEqFinrank α = k' * E := by
  have h1 : DenEqvCondition D D d 1 := botLtIdentity hk.1
  have m : 3 ∣ 3 * 1 * d ^ 2 := dvd_mul_right 3 _
  obtain ⟨a₀, m₀, x₀, specCommRingCat_9, g₀, ⟨E₀, finiteIndexInProof_14⟩, rfl, v₀⟩ := e.matrixInProof_50.subringEqOver 1 d 1 y b submoduleInProof_8 x E p.coprime_one_left cd h1 (yMembership_13 o) (subgroupEquivEqBinaryPolynomial o)
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, rfl, v₁⟩ := e.matrixInProof_50.subringEqOver 1 d α y b' mb' x' E' p.coprime_one_left cd hk (yMembership_13 o) o'
  obtain ⟨a, measureInProof_2, realInProof_3, θ₁, f₀, f₁, z, w₀, w₁, rfl, rfl, F, q⟩ := e.matrixInProof_50.meet _ a₀ m₀ a₁ m₁ _ _ y _ _ finiteIndexInProof_14 o₁
  obtain ⟨k₀, r₀, s₀⟩ := finiteDimensionalNeIsIntegral H m₀ submoduleInProof_8 m dvd_rfl cd h1 v₀ finiteIndexInProof_14 (subgroupEquivEqBinaryPolynomial o)
  obtain ⟨k₁, r₁, s₁⟩ := finiteDimensionalNeIsIntegral H m₁ mb' m dvd_rfl cd hk v₁ o₁ o'
  obtain ⟨l₀, t₀, u₀⟩ := finiteDimensionalNeIsIntegral H measureInProof_2 m₀ m m cd h1 w₀ q (subgroupEquivEqBinaryPolynomial finiteIndexInProof_14)
  obtain ⟨l₁, t₁, u₁⟩ := finiteDimensionalNeIsIntegral H measureInProof_2 m₁ m m cd h1 w₁ q (subgroupEquivEqBinaryPolynomial o₁)
  rw [singleIdentity_4, Matrix.mul_one] at s₀ u₀ u₁
  obtain ⟨u, g, i⟩ := (r₀.valuationLtOne.mul t₀.valuationLtOne).fderivIdentity
  refine ⟨_, a, measureInProof_2, z, realInProof_3.comp specCommRingCat_9, θ₁.comp η₁, _, k₁ * l₁ * u, rfl, rfl, t₀.comp H m₀ r₀, ?_, (r₁.valuationLtOne.mul t₁.valuationLtOne).mul g, ?_⟩
  · rw [mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁)]; exact t₁.comp H m₁ r₁
  · rw [s₁, s₀, u₀, u₁, ← Matrix.mul_assoc k₀, ← Matrix.mul_assoc _ (k₀ * l₀), mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁),
      Matrix.mul_assoc]

end PureShimura.SpecialPointFrobenius
