import P.PureShimuraVarieties.SymplecticEmbeddings.EventuallyImpMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEquivSubCondition
open PureShimura PureShimura.BinaryPolynomialImpl PureShimura.BinaryPolynomialImpl.W Matrix Module PureShimura.L
open PureShimura.Lie (Sub colIdentity)

variable {n c₀ : ℕ} {L : LieLattice n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {β c y : K} {U : subringInProof_5 n K}
def MatrixLocCondition (d : Loc L ι c₀ O β U) : Prop := ∀ c (h : c ≠ 0) (E : Matrix ι ι K), DiagonalMvPolynomialCondition O E → E * E = E → ∀ g : ι → d.Γ,
  (∀ γ : d.Γ, ∃ j, (1 - E) * ((g j)⁻¹ * γ).1.2.1 * E ∈ smImpl O h ∧ (1 - E) * (γ⁻¹ * g j).1.2.1 * E ∈ smImpl O h) →
    ∀ x ∈ U, DiagonalMvPolynomialCondition O (d.ρ x) → (1 - E) * β • d.ρ x * E ∈ smImpl O h
theorem MatrixLocCondition.up {d : Loc L ι c₀ O β U} (s : MatrixLocCondition d) (m : c ∈ O) : MatrixLocCondition (up d m) := fun t h E i e g a x p q => by
  rw [mul_smul, mul_smul_comm, smul_mul_assoc]
  exact Submodule.smul_mem _ (⟨c, m⟩ : O) (s t h E i e g a x p q)
section
variable (O U) (V : subringInProof_5 n K) (ρ : MatrixMvPolynomialCondition n K →ₗ[K] Matrix ι ι K)
def subgroupInProof_4 (g : FlipCondition n K) (h : Matrix ι ι K) : Prop := DiagonalMvPolynomialCondition O g ∧ DiagonalMvPolynomialCondition O h ∧ ∀ x ∈ U, g *ᵥ x ∈ U ∧ (x ∈ V → g *ᵥ x ∈ V) ∧
  h * ρ x = ρ (g *ᵥ x) * h
def matrixInProof_2 (h h' : Matrix ι ι K) : Prop := h * h' = 1 ∧ ∃ g g', g * g' = 1 ∧ subgroupInProof_4 O U V ρ g h ∧ subgroupInProof_4 O U V ρ g' h'
def Ls (c : K) (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < O.valuation c
def MatrixMatrixCondition_12 (β : K) : Prop := ∀ c ≠ 0, ∀ E : Matrix ι ι K, DiagonalMvPolynomialCondition O E → E * E = E → ∀ s s' : ι → Matrix ι ι K,
  (∀ j, matrixInProof_2 O U V ρ (s j) (s' j)) → (∀ h h', matrixInProof_2 O U V ρ h h' → ∃ j, Ls O c ((1 - E) * (s' j * h) * E) ∧
    Ls O c ((1 - E) * (h' * s j) * E)) → ∀ x ∈ U, DiagonalMvPolynomialCondition O (ρ x) → Ls O c ((1 - E) * β • ρ x * E)
variable {O U V ρ}
theorem subgroupInProof_4.mul {g g' h h'} (p : subgroupInProof_4 O U V ρ g h) (q : subgroupInProof_4 O U V ρ g' h') : subgroupInProof_4 O U V ρ (g * g') (h * h') :=
  ⟨O.toSubring.matrix.mul_mem p.1 q.1, O.toSubring.matrix.mul_mem p.2.1 q.2.1, fun x m => by
    obtain ⟨a, b, e⟩ := q.2.2 x m
    obtain ⟨a', b', e'⟩ := p.2.2 _ a
    rw [← mulVec_mulVec]
    exact ⟨a', b' ∘ b, by rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩⟩
theorem subgroupInProof_4.ackMembership : subgroupInProof_4 O U V ρ 1 1 := ⟨one_mem O.toSubring.matrix, one_mem O.toSubring.matrix, fun x m => by simp [m]⟩
end
def valuationBound (d : Loc L ι c₀ O β U) : Loc L ι c₀ O β U :=
  { d with
    Γ := { carrier := {γ | subgroupInProof_4 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.1 γ.2.1 ∧ subgroupInProof_4 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ⁻¹.1.1 γ⁻¹.2.1}
           mul_mem' := fun p q => ⟨p.1.mul q.1, q.2.mul p.2⟩
           one_mem' := ⟨subgroupInProof_4.ackMembership, subgroupInProof_4.ackMembership⟩
           inv_mem' := fun p => ⟨p.2, p.1⟩ }
    grp := fun _ h => h.1 }
theorem valuationBound_78 {d : Loc L ι c₀ O β U} (s : d.SubmoduleSpanCondition) : (valuationBound d).SubmoduleSpanCondition := fun Γ _ a b ⟨π, hAlgebraMapNeZero_2, e⟩ x p q =>
  have l : d.Γ ≤ (valuationBound d).Γ := fun γ m => ⟨d.grp γ m, d.grp _ (inv_mem m)⟩
  Submodule.span_mono (Set.image_mono inf_le_left) (s (Γ ⊓ d.Γ) inf_le_right
    ((Subgroup.inf_relIndex_right _ _).trans_ne fun z => a (Subgroup.relIndex_eq_zero_of_le_right l z))
    ((Subgroup.inf_relIndex_right _ _).trans_le ((Subgroup.relIndex_le_of_le_right l a).trans b))
    ⟨π, hAlgebraMapNeZero_2, fun γ m u => ⟨e γ (l m) u, m⟩⟩ x p q)
theorem subringIff_10 (d : Loc L ι c₀ O β U) : MatrixLocCondition (valuationBound d) ↔ MatrixMatrixCondition_12 O U (d.𝔰 ⊔ d.𝔢) d.ρ β := by
  have k : ∀ γ : (valuationBound d).Γ, matrixInProof_2 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.2.1 γ⁻¹.1.2.1 := fun γ => ⟨γ.1.2.mul_inv, _, _, γ.1.1.mul_inv, γ.2⟩
  have k' : ∀ h h', matrixInProof_2 O U (d.𝔰 ⊔ d.𝔢) d.ρ h h' → ∃ γ : (valuationBound d).Γ, γ.1.2.1 = h ∧ γ⁻¹.1.2.1 = h' := fun h h' ⟨e, g, g', e', p⟩ =>
    ⟨⟨(⟨g, g', e', mul_eq_one_comm.1 e'⟩, ⟨h, h', e, mul_eq_one_comm.1 e⟩), p⟩, rfl, rfl⟩
  refine ⟨fun s c h E i e u u' p a => ?_, fun s c h E i e g a => s c h E i e _ _ (fun j => k (g j)) fun u u' p => ?_⟩
  · choose g g1 g2 using fun j => k' _ _ (p j)
    obtain rfl := funext g1
    obtain rfl := funext g2
    exact s c h E i e g fun γ => a _ _ (k γ)
  · obtain ⟨γ, rfl, rfl⟩ := k' _ _ p
    exact a γ
def kroneckerMapEqTrace (A : FlipCondition n K) : subringInProof_5 n K := LinearMap.ker A.mulVecLin
theorem surjectiveInProof_35 : Function.Surjective (kroneckerMapEqTrace : FlipCondition n K → _) := fun V => by
  obtain ⟨f, h⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := V))
  refine ⟨LinearMap.toMatrix' (LinearMap.id - V.subtype ∘ₗ f), Submodule.ext fun x => ?_⟩
  rw [kroneckerMapEqTrace, LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  exact sub_eq_zero.trans ⟨fun e => Set.mem_of_eq_of_mem e (f x).2, fun m => (congrArg Subtype.val (LinearMap.congr_fun h ⟨x, m⟩)).symm⟩
variable (L c₀ O β y U) in
def submoduleResidueField (Z 𝔢 𝔰 𝔱 : subringInProof_5 n K) (e : Fin n → FlipCondition n K) (ρ : MatrixMvPolynomialCondition n K →ₗ[K] Matrix ι ι K) (f : Fin n → MatrixMvPolynomialCondition n K) : Prop :=
  (submoduleSubgroup_2 L 𝔢 ∧ submoduleSubgroup_2 L U ∧ submoduleSubgroup_2 L 𝔰 ∧ ∀ x ∈ 𝔰, x ∈ 𝔢 ⊔ U) ∧ ((∀ a ∈ Z, CommuteIsHomogeneousCondition L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, CommuteIsHomogeneousCondition L a U) ∧
  ((∀ i, f i ∈ Z ∧ ∀ χ, ∃ m : Finset.Icc (-c₀ : ℤ) c₀, ad L K (f i) * e χ = (m.1 : K) • e χ) ∧
    ∀ x ∈ Z, ∃ a : Fin n → K, ∑ i, a i • f i = x) ∧ (∀ a, CommuteIsHomogeneousCondition L a (Z ⊔ 𝔢 ⊔ 𝔰) → CommuteIsHomogeneousCondition L a U) ∧
  (((∀ χ, e χ * e χ = e χ) ∧ (∀ χ ψ, χ ≠ ψ → e χ * e ψ = 0) ∧ ∑ χ, e χ = 1) ∧ (∀ χ, DiagonalMvPolynomialCondition O (β • e χ)) ∧ (∀ x ∈ 𝔱, x ∈ 𝔰) ∧
    (∀ x ∈ 𝔰, CommuteIsHomogeneousCondition L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ∃ a : Fin n → K, ∑ i, a i • e i = ad L K s) ∧ (β ∈ O ∧ submonoidInProof_5 L O β 𝔢) ∧
  ((∀ x ∈ U, ∀ z ∈ U, ρ x = ρ z → x = z) ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (colIdentity L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧
    (subalgebraInProof O x → DiagonalMvPolynomialCondition O (β • ρ x)) ∧ ((∀ a ∈ U, DiagonalMvPolynomialCondition O (ρ a) → (ρ x * ρ a).trace ∈ O) → DiagonalMvPolynomialCondition O (β • ρ x))) ∧
  MatrixMatrixCondition_12 O U (𝔰 ⊔ 𝔢) ρ β ∧ ∃ x ∈ U, (∀ a ∈ U, subalgebraInProof O a → x ⬝ᵥ isKillingDistinct L K *ᵥ a ∈ O) ∧ ∃ i, y = x i
variable (L ι c₀ O) in
def matrixPowerSeries (p : K × K) : Prop := ∃ (u z e s t : FlipCondition n K) (ε : Fin n → FlipCondition n K) (r : Fin n → Matrix ι ι K) (f : Fin n → MatrixMvPolynomialCondition n K),
  submoduleResidueField c₀ L O p.1 p.2 (kroneckerMapEqTrace u) (kroneckerMapEqTrace z) (kroneckerMapEqTrace e) (kroneckerMapEqTrace s) (kroneckerMapEqTrace t) ε (Fintype.linearCombination K r) f
variable (L ι c₀ O) in
def polynomialInProof_2 (p : K × K) : Prop := ∃ (U : subringInProof_5 n K) (d : Loc L ι c₀ O p.1 U), MatrixLocCondition (valuationBound d) ∧
  ∃ x ∈ U, (∀ a ∈ U, subalgebraInProof O a → x ⬝ᵥ isKillingDistinct L K *ᵥ a ∈ O) ∧ ∃ i, p.2 = x i
open Polynomial in
theorem avImpl {A E : FlipCondition n K} {t : K} (h : A * E = t • E) (p : ℤ[X]) : aeval A p * E = aeval t p • E := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, ← Algebra.smul_def, algebraMap_smul]
  | add p q a b => rw [map_add, map_add, add_mul, add_smul, a, b]
  | monomial k a b => rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, mul_assoc, h, mul_smul_comm, b,
      smul_smul, mul_comm]
theorem polynomialIff_7 [CharZero K] {p : K × K} : matrixPowerSeries c₀ L ι O p ↔ polynomialInProof_2 c₀ L ι O p := by
  have pr : ∀ t : K, Polynomial.aeval t (∏ i ∈ Finset.Icc (-c₀ : ℤ) c₀, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 ↔
      ∃ m : Finset.Icc (-c₀ : ℤ) c₀, t = m.1 := fun t => by simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨u, z, e, s, t, ε, r, f, a1, a2, ⟨a3, hInlEqA3⟩, a4Impl, ⟨ackBound_2, ackBound_3, a7, ackBound_5, valuationBoundContainsSpecialLe⟩, b1Impl, b2Impl, b3Impl, b4Impl⟩
    refine ⟨_, ⟨kroneckerMapEqTrace z, kroneckerMapEqTrace e, kroneckerMapEqTrace s, ε, _, ⊥, ⟨⟨eqBotIffNegMem a1.1, eqBotIffNegMem a1.2.1, eqBotIffNegMem a1.2.2.1, a1.2.2.2⟩, a2, fun x m => ?_, a4Impl⟩,
      ⟨⟨⟨ackBound_2.1, ackBound_2.2.1⟩, ackBound_2.2.2⟩, ackBound_3, _, a7, ackBound_5, fun x m => (Submodule.mem_span_range_iff_exists_fun K).2 (valuationBoundContainsSpecialLe x m)⟩, b1Impl, b2Impl,
      fun γ m => Subgroup.mem_bot.1 m ▸ subgroupInProof_4.ackMembership⟩, (subringIff_10 _).2 b3Impl, b4Impl⟩
    obtain ⟨a, rfl⟩ := hInlEqA3 x m
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a3 i).1, (mul_one _).symm.trans ?_⟩)
    rw [← ackBound_2.2.2, Finset.mul_sum]
    exact Finset.sum_eq_zero fun χ _ => ((a3 i).2 χ).elim fun m h => by rw [avImpl h, (pr _).2 ⟨m, rfl⟩, zero_smul]
  · rintro ⟨U, d, b3Impl, b4Impl⟩
    rw [subringIff_10] at b3Impl
    obtain ⟨Z, E, S, ε, ρ, Γ, ⟨a1, a2, a3, a4Impl⟩, ⟨ackBound_2, ackBound_3, T, a7, ackBound_5, valuationBoundContainsSpecialLe⟩, b1Impl, b2Impl, b0Impl⟩ := d
    obtain ⟨f, f1, f2⟩ := sumEqX (S := {z ∈ Z | Zd c₀ (ad L K z)}) ⟨zero_mem _, by
      rw [Zd, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [valueEqZero]⟩
    obtain ⟨r, rfl⟩ : ∃ r, Fintype.linearCombination K r = ρ := ⟨fun i => ρ (Pi.single i 1), LinearMap.ext fun x => by
      simp only [Fintype.linearCombination_apply, ← map_smul, ← map_sum, ← pi_eq_sum_univ']⟩
    obtain ⟨u, rfl⟩ := surjectiveInProof_35 U
    obtain ⟨z, rfl⟩ := surjectiveInProof_35 Z
    obtain ⟨e, rfl⟩ := surjectiveInProof_35 E
    obtain ⟨s, rfl⟩ := surjectiveInProof_35 S
    obtain ⟨t, rfl⟩ := surjectiveInProof_35 T
    have hSubmoduleIdentity_125 := fun x m => (Submodule.mem_span_range_iff_exists_fun K).1 (valuationBoundContainsSpecialLe x m)
    refine ⟨u, z, e, s, t, ε, r, f, ⟨submoduleSubgroup_4 a1.1, submoduleSubgroup_4 a1.2.1, submoduleSubgroup_4 a1.2.2.1, a1.2.2.2⟩, a2, ⟨fun i => ⟨(f1 i).1, fun χ => ?_⟩,
      fun x m => f2 x (a3 m)⟩, a4Impl, ⟨⟨ackBound_2.idem, ackBound_2.ortho, ackBound_2.complete⟩, ackBound_3, a7, ackBound_5, hSubmoduleIdentity_125⟩, b1Impl, b2Impl, b3Impl, b4Impl⟩
    obtain ⟨a, h⟩ := hSubmoduleIdentity_125 _ (Submodule.mem_sup_right (f1 i).1)
    have k : ad L K (f i) * ε χ = a χ • ε χ := by
      rw [← h, Finset.sum_mul, Finset.sum_eq_single χ (fun ψ _ o => by rw [smul_mul_assoc, ackBound_2.ortho o, smul_zero]) (by simp),
        smul_mul_assoc, (ackBound_2.idem χ).eq]
    obtain o | o := smul_eq_zero.1 ((avImpl k _).symm.trans ((congrArg (· * ε χ) (f1 i).2).trans (zero_mul _)))
    · obtain ⟨m, o⟩ := (pr _).1 o
      exact ⟨m, by rw [k, o]⟩
    · exact ⟨⟨0, by simp⟩, by rw [o, mul_zero, smul_zero]⟩
theorem polynomialInProof_2.mvPolynomialIdentity {u u' : K} (a : u ∈ O) (b : u' ∈ O) : polynomialInProof_2 c₀ L ι O (β, y) → polynomialInProof_2 c₀ L ι O (u * β, u' * y) :=
  fun ⟨U, d, s, x, m, h, i, e⟩ => ⟨U, up d a, s.up a, u' • x, U.smul_mem _ m, fun z p q => smul_dotProduct u' x _ ▸ mul_mem b (h z p q),
    i, congrArg (u' * ·) e⟩

end PureShimuraBounds.SubgroupEquivSubCondition
