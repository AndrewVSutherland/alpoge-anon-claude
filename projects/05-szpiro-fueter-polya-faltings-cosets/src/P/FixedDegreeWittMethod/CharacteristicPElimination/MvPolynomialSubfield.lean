module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.Bound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer.TotalDegreeMonomialLeInlInjectiveTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.RationalPointInProof HomSuccSubOneTheory

variable {α β σ φ : Type} {κ : ℕ}

def toLexIdentity (β σ : Type) (κ : ℕ) (a : α) : SubalgebraCarrier α β σ κ := .inl (.inl a)
def matrixInProof_26 (j : Fin 3) : SubalgebraCarrier α β σ κ := .inr (.inl j)
def sumIffAeval (b : DegreeMvPolynomialCarrier σ κ) : SubalgebraCarrier α β σ κ := .inr (.inr (.inl b))
def mapDomainEqDegree (b i : DegreeMvPolynomialCarrier σ κ) : SubalgebraCarrier α β σ κ := .inr (.inr (.inr (.inl (b, i))))
def idealSpan_4 (b i : DegreeMvPolynomialCarrier σ κ) : SubalgebraCarrier α β σ κ := .inr (.inr (.inr (.inr (b, i))))

def valueEqZero_46 (κ : ℕ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α) (E : ℕ) :
    subalgebraInProof_9 β σ κ → MvPolynomial (SubalgebraCarrier α β σ κ) ℤ
  | .inl w => rename (toLexIdentity β σ κ) den * X (.inl (.inr w)) - rename (toLexIdentity β σ κ) (num w)
  | .inr (.inl j) => if j = 0 then X (matrixInProof_26 0) - rename (toLexIdentity β σ κ) den else X (matrixInProof_26 2) - (1 + X (matrixInProof_26 1) * X (matrixInProof_26 0) ^ E)
  | .inr (.inr (b, i)) => X (idealSpan_4 b i) - (X (sumIffAeval b) * rename (toLexIdentity β σ κ ∘ e) (monomial i.1 1) + X (matrixInProof_26 2) * X (mapDomainEqDegree b i))

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def mvPolynomialSubfield (p : ℕ) [Fact p.Prime] (n : ℕ) (ι : Type) : MvPolynomial ι ℤ →+* MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n ι :=
  (grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)).toRingHom.comp (MvPolynomial.map (Int.castRingHom _))

theorem grpOverIdentity_25 {ι : Type} (F : MvPolynomial ι ℤ) :
    mvPolynomialSubfield p n ι F = grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) F) := rfl

theorem subfieldIdentity_29 {ι : Type} (l : ι) : mvPolynomialSubfield p n ι (X l) = grpOverInr p (ResidueGeometry.PrimeFieldClosure p) n l := by
  rw [grpOverIdentity_25, map_X, grpOver, aeval_X, grpOverInr]

theorem evalIdentity_112 {ι : Type} (F : MvPolynomial ι ℤ) : mvPolynomialSubfield p n ι F = aeval (grpOverInr p (ResidueGeometry.PrimeFieldClosure p) n) F := by
  have : mvPolynomialSubfield p n ι = (aeval (grpOverInr p (ResidueGeometry.PrimeFieldClosure p) n) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [subfieldIdentity_29]
  exact DFunLike.congr_fun this F

theorem depBound_11 {ι : Type} {K : Type} [Field K] {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) :
    submoduleDep p (fun _ : ι => n) K ω x ≤ submoduleDep p (fun _ : ι => n) K ω y := fun _ hA => sMemSubmodule hA h

theorem submoduleBound_82 {ι κ' : Type} {K : Type} [Field K] {k k' : ℕ} (h : k ≤ k') (r : Pt p κ' (MatrixCoeffCarrier K n ι)) :
    submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r := Submodule.map_mono (inf_le_inf_left _ (depBound_11 (Nat.cast_le.2 h)))

theorem aMemSubmoduleDep {ι : Type} {K : Type} [Field K] {τ : ι → ℝ} {t₀ c : ℝ} {A : MatrixCoeffCarrier K n ι} (h₀ : 0 ≤ t₀) (hτ : ∀ l, τ l ≤ t₀)
    (h : A ∈ submoduleDep p _ K 1 c) : A ∈ submoduleDep p _ K τ (t₀ * c) := by
  refine depIffSupport.2 fun a ha => (supportIdentitySumLeSumLe hτ a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (depIffSupport.1 h a ha) h₀)
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem hEqCoeff_2 [Fintype (DegreeMvPolynomialCarrier σ κ)] {K : Type} [CommRing K] {h : MvPolynomial σ K} (hh : h.IsHomogeneous κ) :
    h = ∑ i : DegreeMvPolynomialCarrier σ κ, h.coeff i.1 • monomial i.1 (1 : K) := by
  classical
  ext a
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases ha : a.degree = κ
  · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun i _ hi => if_neg fun e => hi (Subtype.ext e)) (by simp), if_pos rfl]
  · rw [hh.coeff_eq_zero ha]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun e : i.1 = a => ha (e ▸ i.2)).symm

theorem wittVectorCoeffTruncate {S : Type} [CommRing S] {x y : WittVector p S}
    (h : WittVector.truncate n x = WittVector.truncate n y) : rowInProof n x y := fun j hj => by
  simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

theorem subfieldInProof_113 (hB : PrimeCharPCondition_76) [Fintype α] [Fintype β] (hn : 0 < n) (den : MvPolynomial α ℤ) :
    aevalIdentityInl p (ResidueGeometry.PrimeFieldClosure p) n (β := β) (up p den) = mvPolynomialSubfield p n _ (rename .inl den) := by
  rw [grpOverIdentity_25, (hB p _ _ n hn).1, aevalIdentityInl, subfieldEqAeval_3, aeval_rename]
  rfl

theorem hNeIsHomogeneous_4 (hT : BallEtaleSizedIteratesData) (h3 : PrimeSubmoduleCondition_5) (hB : PrimeCharPCondition_76) [Fintype α] [Fintype β] [Fintype (DegreeMvPolynomialCarrier σ κ)]
    (hn : 0 < n) {k a t E k' mulIdentity_70 : ℕ} (hk : 0 < k) {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α}
    {u : φ → α} (hden : den.totalDegree ≤ k) {P : MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n (α ⊕ β)}
    {𝒳 : Submodule (ResidueGeometry.PrimeFieldClosure p) (MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n (α ⊕ β))}
    (out : SubmoduleDegSubmoduleDepDenData p (ResidueGeometry.PrimeFieldClosure p) n (up p den) (fun l => up p (num l)) e u a t κ E k' P 𝒳)
    {τ : SubalgebraCarrier α β σ κ → ℝ} {γ₀ : ℝ} {γ : ℕ → ℝ} (hτ : ∀ l, 0 ≤ τ (.inl l) ∧ τ (.inl l) ≤ k) (linkInProof_2 : 0 ≤ γ₀)
    (hP : P ∈ submoduleDep p _ _ (τ ∘ .inl) γ₀) (g0Impl : γ 0 = k * k') (g1 : γ 1 = a * γ₀ + k * t) (g2 : 0 ≤ γ 2)
    (hy : ∀ b i, τ (idealSpan_4 b i) ≤ γ 2) (hDetNeZero : 2 * (k' + k * E + κ + 1) + 2 ≤ mulIdentity_70) :
    ∃ h : MvPolynomial σ (ResidueGeometry.PrimeFieldClosure p), h ≠ 0 ∧ h.IsHomogeneous κ ∧ ∀ b,
      ∑ i : DegreeMvPolynomialCarrier σ κ, h.coeff i.1 • mvPolynomialSubfield p n _ (X (idealSpan_4 b i)) ∈
        null p (ResidueGeometry.PrimeFieldClosure p) n mulIdentity_70 (fun i => aeval (aevalIdentity p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p)) (valueEqZero_46 κ den num e E i)) τ γ
          (maximalIdealEqLog (mvPolynomialSubfield p n _ (X (matrixInProof_26 2))) fun f => mvPolynomialSubfield p n _ (X (toLexIdentity β σ κ (u f))) ^ a) 3 := by
  obtain ⟨-, -, -, hdiscInProof_3, -⟩ := hT p (ResidueGeometry.PrimeFieldClosure p) n
  obtain ⟨pd, -, -, pb, existsIsUnitFactorial_2⟩ := hdiscInProof_3 (Sum.inl : α ⊕ β → SubalgebraCarrier α β σ κ) Sum.inl_injective
  obtain ⟨b1Impl, b2Impl, b3Impl, -⟩ := hB p (ResidueGeometry.PrimeFieldClosure p) (SubalgebraCarrier α β σ κ) n hn
  obtain ⟨h, h0, hh, htop⟩ := out.top
  set π := pull p (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl : α ⊕ β → SubalgebraCarrier α β σ κ) with hπ
  set r : Pt p (subalgebraInProof_9 β σ κ) (MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n (SubalgebraCarrier α β σ κ)) :=
    fun i => aeval (aevalIdentity p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p)) (valueEqZero_46 κ den num e E i) with hr
  set traceEqMul_2 := k' + k * E + κ + 1 with hkT
  have kkImpl : (k' : ℝ) ≤ traceEqMul_2 := Nat.cast_le.2 (by omega)
  have hDenIdentity_13 : ∀ i, mvPolynomialSubfield p n _ (valueEqZero_46 κ den num e E i) ∈ submoduleInProof_15 p _ n traceEqMul_2 r := fun i => by
    rw [grpOverIdentity_25, b1Impl]
    exact b2Impl _ r traceEqMul_2 i (by omega)
  have hRenameIdentity_7 : ∀ F, π (mvPolynomialSubfield p n _ F) = mvPolynomialSubfield p n _ (rename .inl F) := fun F => by
    rw [grpOverIdentity_25, pb, grpOverIdentity_25, map_rename]
  have hDenEqRename : π (aevalIdentityInl p _ n (up p den)) = mvPolynomialSubfield p n _ (rename (toLexIdentity β σ κ) den) := by
    rw [subfieldInProof_113 hB hn, hRenameIdentity_7, rename_rename]
    rfl
  have hEqInProof_14 : ∀ l, π (aevalIdentityInl_2 p _ n l) = mvPolynomialSubfield p n _ (X (toLexIdentity β σ κ l)) := fun l => by
    have : aevalIdentityInl_2 p (ResidueGeometry.PrimeFieldClosure p) n (β := β) l = mvPolynomialSubfield p n _ (X (.inl l)) := (subfieldIdentity_29 _).symm
    rw [this, hRenameIdentity_7, rename_X]
    rfl
  have hSubmoduleDepIdentity_12 : ∀ {A}, A ∈ submoduleDep p _ _ 1 k' → π A ∈ submoduleDep p _ _ 1 traceEqMul_2 := fun hA => sMemSubmodule (pd 1 _ _ hA) kkImpl
  have hSubmoduleEqBy_62 : (submoduleInProof_15 p _ n k' (rel p _ n (up p den) fun l => up p (num l))).map π.toLinearMap ≤ submoduleInProof_15 p _ n traceEqMul_2 r := by
    refine (existsIsUnitFactorial_2 Sum.inl _ r k' Sum.inl_injective fun w => ?_).trans (submoduleBound_82 (by omega) r)
    refine wittVectorCoeffTruncate ?_
    have tr : ∀ l, WittVector.truncate n (WittVector.map π.toRingHom (aevalIdentity p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p) l)) =
        WittVector.truncate n (aevalIdentity p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p) (.inl l : SubalgebraCarrier α β σ κ)) := fun l =>
      wittVectorIdentity_2 (dep := fun _ => n) (fun s => aevalIdentity p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p) (.inl s : SubalgebraCarrier α β σ κ)) l
    simp only [hr, rel, valueEqZero_46, subfieldEqAeval_3, map_sub, map_mul, aeval_X, aeval_rename, mvPolynomialIdentity_7, tr]
    rfl
  have hSubmoduleSubfield : ∀ {N : Submodule (ResidueGeometry.PrimeFieldClosure p) _} {N' : Submodule (ResidueGeometry.PrimeFieldClosure p) _} {A}, A ∈ N * submoduleDep p _ _ 1 k' → N.map π.toLinearMap ≤ N' → π A ∈ N' * submoduleDep p _ _ 1 traceEqMul_2 := by
    intro N N' A hA hN
    have := Submodule.mem_map_of_mem (f := π.toLinearMap) hA
    rw [Submodule.map_mul] at this
    refine mul_le_mul' hN ?_ this
    rintro _ ⟨x, hx, rfl⟩
    exact hSubmoduleDepIdentity_12 hx
  have hSubalgebraCarrierEqSubfield : ∀ l, mvPolynomialSubfield p n (SubalgebraCarrier α β σ κ) (X l) ∈ submoduleDep p _ _ 1 1 := fun l => subfieldIdentity_29 (p := p) (n := n) l ▸ submoduleDepMembership_3 hn l
  have k1Impl : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hRenameEqBy_2 : mvPolynomialSubfield p n _ (rename (toLexIdentity β σ κ) den) ∈ submoduleDep p _ _ 1 k := by
    rw [evalIdentity_112]
    exact aevalMemSubmoduleDep_2 hn ((totalDegree_rename_le _ _).trans hden)
  have hEqInProof_34 : π (grpOver p _ _ (rename (fun s => Sum.inl (e s)) h)) =
      ∑ i : DegreeMvPolynomialCarrier σ κ, h.coeff i.1 • mvPolynomialSubfield p n _ (rename (toLexIdentity β σ κ ∘ e) (monomial i.1 1)) := by
    rw [pb, rename_rename]
    conv_lhs => rw [hEqCoeff_2 hh]
    simp only [map_sum, map_smul, grpOverIdentity_25, map_rename, map_monomial, map_one]
    rfl
  refine ⟨h, h0, hh, fun b => h3 p _ _ _ φ n traceEqMul_2 mulIdentity_70 r τ γ _ (mvPolynomialSubfield p n _ (X (matrixInProof_26 1)))
    (mvPolynomialSubfield p n _ (rename (toLexIdentity β σ κ) den) ^ E) (π (grpOver p _ _ (rename (fun s => Sum.inl (e s)) h)))
    (mvPolynomialSubfield p n _ (X (sumIffAeval b))) (∑ i : DegreeMvPolynomialCarrier σ κ, h.coeff i.1 • mvPolynomialSubfield p n _ (X (mapDomainEqDegree b i))) _ _ (𝒳.map π.toLinearMap) hDetNeZero
    (by omega) ?_ (hSubalgebraCarrierEqSubfield _) ?_ (hSubalgebraCarrierEqSubfield _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have tendstoGtAtTop := hDenIdentity_13 (.inr (.inl 0))
    have r1 := hDenIdentity_13 (.inr (.inl 1))
    simp only [valueEqZero_46, if_true, one_ne_zero, if_false, map_sub, map_add, map_one, map_mul, map_pow] at tendstoGtAtTop r1
    have aMemIntermediateField := (Commute.all (mvPolynomialSubfield p n (SubalgebraCarrier α β σ κ) (X (matrixInProof_26 0))) (mvPolynomialSubfield p n _ (rename (toLexIdentity β σ κ) den))).geom_sum₂_mul E
    have hS : mvPolynomialSubfield p n (SubalgebraCarrier α β σ κ) (X (matrixInProof_26 1)) * ∑ i ∈ Finset.range E, mvPolynomialSubfield p n _ (X (matrixInProof_26 0)) ^ i *
        mvPolynomialSubfield p n _ (rename (toLexIdentity β σ κ) den) ^ (E - 1 - i) ∈ submoduleDep p _ _ 1 traceEqMul_2 := by
      refine sMemSubmodule (mulMemDep (hSubalgebraCarrierEqSubfield _) (Submodule.sum_mem _ fun i hi => sMemSubmodule (y := (k * E : ℕ))
        (mulMemDep (powMemDep (sMemSubmodule (hSubalgebraCarrierEqSubfield _) k1Impl) i) (powMemDep hRenameEqBy_2 _)) ?_)) (by exact_mod_cast (by omega : 1 + k * E ≤ traceEqMul_2))
      have : i * k + (E - 1 - i) * k ≤ k * E := by
        rw [← add_mul, mul_comm]
        exact Nat.mul_le_mul_left k (by have := Finset.mem_range.1 hi; omega)
      exact_mod_cast this
    have one : (1 : MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n (SubalgebraCarrier α β σ κ)) ∈ submoduleDep p _ _ 1 traceEqMul_2 :=
      sMemSubmodule (by simpa using powMemDep (hSubalgebraCarrierEqSubfield (matrixInProof_26 0)) 0) (Nat.cast_nonneg _)
    convert add_mem (Submodule.mul_mem_mul r1 one) (Submodule.mul_mem_mul tendstoGtAtTop hS) using 1
    linear_combination (-mvPolynomialSubfield p n (SubalgebraCarrier α β σ κ) (X (matrixInProof_26 1))) * aMemIntermediateField
  · exact sMemSubmodule (powMemDep hRenameEqBy_2 E) (by exact_mod_cast (by rw [mul_comm]; omega : E * k ≤ traceEqMul_2))
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hSubalgebraCarrierEqSubfield _)
  · rw [hEqInProof_34]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [evalIdentity_112]
    refine aevalMemSubmoduleDep_2 hn ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_))
    have : i.1.sum (fun _ => id) = κ := i.2
    omega
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hSubalgebraCarrierEqSubfield _)
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have := b3Impl (X (idealSpan_4 b i)) τ (γ 2) g2 fun l hl => by
      rw [vars_X, Finset.mem_singleton] at hl
      exact hl ▸ hy b i
    rw [grpOverIdentity_25, map_X]
    simpa using this
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => hSubmoduleDepIdentity_12 (out.deg hx)
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => g1 ▸ pd τ _ _ (out.tau _ k γ₀ (Nat.cast_nonneg _) hτ linkInProof_2 hP hx)
  · rintro f _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB1, hB2, frameInProof_3⟩ := out.loc f x hx
    have e1 : π.toLinearMap x - mvPolynomialSubfield p n _ (X (toLexIdentity β σ κ (u f))) ^ a * π B = π (x - aevalIdentityInl_2 p _ n (u f) ^ a * B) := by
      rw [map_sub, map_mul, map_pow, hEqInProof_14]
      rfl
    have d1 := sub_mem (out.deg hx) hB2
    refine ⟨π B, hSubmoduleDepIdentity_12 hB1, e1 ▸ hSubmoduleDepIdentity_12 d1, e1 ▸ g0Impl ▸ pd τ _ _ (aMemSubmoduleDep (Nat.cast_nonneg _) (fun l => (hτ l).2) d1), ?_⟩
    rw [e1, ← hDenEqRename, ← map_pow, ← map_mul]
    exact hSubmoduleSubfield frameInProof_3 hSubmoduleEqBy_62
  · rw [← hDenEqRename, ← map_pow, ← map_mul]
    exact hSubmoduleSubfield htop ((Submodule.map_sup _ _ _).trans_le (sup_le_sup_left hSubmoduleEqBy_62 _))
  · rw [hEqInProof_34, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (h.coeff i.1) (hDenIdentity_13 (.inr (.inr (b, i))))
    simpa only [valueEqZero_46, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm] using this

end Arithmetic.WittVectorMethod.IntegerPointTransfer.TotalDegreeMonomialLeInlInjectiveTheory
