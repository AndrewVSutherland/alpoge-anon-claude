import P.PadicFrobeniusMethod.FrobeniusDeformations.ExsTriv

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing MvPowerSeries
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
open SubgroupZModCondition (isAlgebraicIff)
open ChevalleyGroups.TwoValMulTheory (supLeMaxBoundMem)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L M N N' d : ℕ} {r : subringPadicAlgCl e.toLoc} {𝔞 : AdImpl r N}
  {P P' Q Q' : Pt e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : FlipCondition e.s.N A}
theorem existsSingleMembership_2 (h3 : 3 < p) {j : ℕ} {κ} (h : ∀ M : ℕ, M.Coprime p → ∃ α, DenEqvCondition D D (p ^ j) α ∧ SubfieldCoprimeCondition M (matrixInProof_10 p α) κ ∧ matrixInProof_10 p α ∈ existsSingle D p 3) :
    κ ∈ existsSingle D p 3 := by
  choose! α u v w using h
  choose! A hA using fun M c => (addIff_2.1 (u M c)).2.2.2.2.1
  have p0 : p ^ j ≠ 0 := pow_ne_zero _ mvPolynomialIsHomogeneous.ne_zero
  haveI : NeZero (p ^ j * p ^ j) := ⟨mul_ne_zero p0 p0⟩
  let cl : ℕ → FlipCondition D.n (ZMod (p ^ j * p ^ j)) := fun M => (A M).map Int.cast
  obtain ⟨c, hc⟩ : ∃ c, ∀ M : ℕ, M.Coprime p → ∃ M' : ℕ, M'.Coprime p ∧ M ∣ M' ∧ cl M' = c := by
    by_contra! z
    choose m s t using z
    exact t _ _ (Nat.Coprime.prod_left fun c _ => s c) (Finset.dvd_prod_of_mem m (Finset.mem_univ _)) rfl
  have key : ∀ M M' : ℕ, M.Coprime p → M'.Coprime p → cl M = cl M' → ∃ Z, isAlgebraicIff Z = ((1 : ℕ) : ℚ) • ((α M)⁻¹ * α M') := fun M M' s s' t => by
    obtain ⟨B, hB⟩ := (addIff_2.1 (u M s)).2.2.2.2.2
    choose Z hZImpl using fun a b => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ t a b)
    have q : ((p ^ j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p0
    have : α M' = α M + ((p ^ j : ℕ) : ℚ) • isAlgebraicIff (of Z) := Matrix.ext fun a b => mul_left_cancel₀ q (by
      have h1 : ((A M a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M s) a b
      have h2 : ((A M' a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M' s') a b
      have h3 := congrArg (Int.cast : ℤ → ℚ) (hZImpl a b)
      rw [Int.cast_sub, h1, h2, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h3
      show _ = _ * (α M a b + _ * (Z a b : ℚ))
      linear_combination h3)
    exact ⟨1 + B * of Z, ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans (show isAlgebraicIff 1 + isAlgebraicIff _ = _ by
      rw [matrixEqOne_5, mulIdentity_7, hB, this, mul_add, mulEqOne_2 (u M s), Nat.cast_one, one_smul, smul_mul_assoc, mul_smul_comm])⟩
  obtain ⟨M₀, c₀, -, t₀⟩ := hc 1 (Nat.coprime_one_left p)
  have i := matrixIdentity_45 (p := p) (u M₀ c₀) ▸ existsSingleMembership h3 (w M₀ c₀)
  rw [← one_mul κ, ← matrixEqOne_13 (u M₀ c₀), mul_assoc]
  refine mulMemExistsSingle (w M₀ c₀) (kMemExistsSingle h3 fun M _ s => ?_)
  obtain ⟨M', s', l, t⟩ := hc M s
  obtain ⟨-, g1, g2, continuousLinearMapInProof, -⟩ := addIff_2.1 (mulApplyOfRealAdd (addIff (u M₀ c₀)) (u M' s'))
  obtain ⟨γ, m, q⟩ := ratLog (addIff_2.2 ⟨one_pos, g1, g2, continuousLinearMapInProof, key _ _ c₀ s' (t₀.trans t.symm), by
    rw [Matrix.mul_inv_rev, inv_eq_left_inv (mulEqOne_3 (u M₀ c₀))]; exact key _ _ s' c₀ (t.trans t₀.symm)⟩) (Nat.coprime_one_left p)
    three_pos (c3Impl h3) (matrixIdentity_17 (p := p) _ _ ▸ mulMemExistsSingle i (w M' s'))
  exact ⟨γ, m, normIff_2.2 fun z => by
    rw [← q, matrixIdentity_17]
    exact (haPowZero (norm_nonneg _)).coeffMemW ((normIff_2.1 (v M' s') z).mono (oneDivisibility z l)) (norm_nonneg _) (existsSingleNormNonneg i)
      ((normIff_2.1 (v M' s') z).symm.subAddCancelMono (normLeHouse z _) (existsSingleNormNonneg (w M' s')))⟩
theorem submonoidInProof_12 (h : submonoidInProof_4 e N Γ) (h' : submonoidInProof_4 e N' Γ') : submonoidInProof_4 e (N + N') (Γ * Γ') := fun F _ _ f =>
  let ⟨g, u, t⟩ := h F f; let ⟨g', u', t'⟩ := h' F f
  ⟨g * g', mul_mem u u', by rw [Matrix.map_mul, t, t', smul_mul_smul_comm, pow_add]⟩
theorem submonoidInProof_16 (h : submonoidInProof_4 e N Γ) (τ : A →+* B) : submonoidInProof_4 e N (Γ.map τ) := fun F _ _ f => h F (f.comp τ)
theorem submonoidInProof_20 (t : IsUnit (2 : A)) (h : Γ ∈ ChevalleyGroups.G e.H ⊤ ⊤) : submonoidInProof_4 e 0 Γ := fun _ _ _ f =>
  ⟨_, supLeMaxBoundMem f t (fun _ _ => trivial) h, by rw [pow_zero, one_smul]⟩
theorem submonoidDerivationSubmodule : submonoidInProof_4 e 1 (derivationSubmodule p e.H e.μ A) := fun F _ _ f =>
  have z : (p : F) ≠ 0 := Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero
  ⟨_, ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem (-e.μ) (u := Units.mk0 _ z) trivial trivial), by
    rw [derivationSubmoduleIdentity, derivationSubmodule, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (finsuppLeN e.tosubmoduleInProof_7 i)
    rw [Pi.smul_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0, smul_eq_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ z,
      dotProduct_neg, Int.toNat_of_nonneg (by omega)]
    rfl⟩
theorem submonoidInProof_23 {φ : A →+* A} (h : submonoidInProof_4 e 1 Γ) (N : ℕ) : submonoidInProof_4 e N (submonoidCharZero φ Γ N) := by
  induction N with
  | zero => exact fun _ _ _ f => ⟨1, one_mem _, by rw [pow_zero, one_smul]; exact Matrix.map_one _ (map_zero f) (map_one f)⟩
  | succ N i => exact submonoidInProof_12 (submonoidInProof_16 i φ) h
def LieSubtypeCondition (e : padicAlgCl D 𝒞 p) : Prop := ∀ k : FlipCondition e.s.N e.W, Lie.IsUnitCondition e.H.L k → e.C (k.map e.W.subtype) ∈ ChevalleyGroups.G e.H ⊤ ⊤ → k ∈ ChevalleyGroups.G e.H ⊤ ⊤
theorem valuationBound_5 (k : subringInProof_10 submoduleSubmonoidEnd) (aut : ChevalleyGroups.SubfieldCountableCondition) : subringInProof_10 LieSubtypeCondition := (k.depGt ((subringGtTop aut).depGt (subringGtTop ChevalleyGroups.genSubmodule))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := subringInProof_56 (e := e) κ.elimBound l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.valuationLtOne κ.pW).starIdentity
  have w := u _ o
  have w' := u ℂ (subringInProof_56 κ.elimBound l j fun _ => trivial)
  rw [(v _ ⊤ (subringInProof_56 κ.elimBound l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (subringInProof_56 κ.elimBound l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (isUnitOneDiagonal (Λ := ⊤)).1
  have q : ∀ {δ : FlipCondition e.s.N ℤ} {k k₀ : FlipCondition e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (aevalIdentity_7 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, supLeMaxBoundMem j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (supLeMaxBoundMem j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact gIdentity_2 (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀
def Ni (e : padicAlgCl D 𝒞 p) : Prop := ∀ d (α : FlipCondition D.n ℚ) y (E : subringInProof_4 e), DenEqvCondition D D d α → matrixInProof_10 p α ∈ existsSingle D p 3 → matrixInProof_3.Frame e.s y E →
  ∃ g : FlipCondition e.s.N ℂ, g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ) ∧ E * idealEqFinrank α = g * E
theorem constantCoeffIdentity_8 (r : subringPadicAlgCl e.toLoc) (G : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)) (N : ℕ) :
    (G.map (r.φ₁ ^ N : _ →+* _)).map constantCoeff = (G.map constantCoeff).map (e.toRingHomSubtype ^ N : _ →+* _) := by
  induction N with
  | zero => rfl
  | succ N i => rw [← unfoldSystemEq, ← unfoldSystemEq, ← i]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun (constantCoeffIdentity r) _).symm
namespace submoduleSubmonoidEnd
variable (κ : submoduleSubmonoidEnd e)
include κ
theorem hMemSubalgebra {F : Type} [CommRing F] (j : e.W →+* F) {g h : FlipCondition e.s.N F} (u : g ∈ ChevalleyGroups.G e.H ⊤ ⊤) (v : g * h ∈ ChevalleyGroups.G e.H ⊤ ⊤) :
    h ∈ ChevalleyGroups.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [← mul_assoc, mul_eq_one_comm.1 i, one_mul] using mul_mem m v
theorem hMemSubalgebra_2 {F : Type} [CommRing F] (j : e.W →+* F) {g h : FlipCondition e.s.N F} (u : g ∈ ChevalleyGroups.G e.H ⊤ ⊤) (v : h * g ∈ ChevalleyGroups.G e.H ⊤ ⊤) :
    h ∈ ChevalleyGroups.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [mul_assoc, i, mul_one] using mul_mem v m
theorem mapDomainEqDegree (j : e.W →+* A) : IsUnit (2 : A) := .of_mul_eq_one_right _ ((κ.valuationLtOne κ.pW).map j).starIdentity
theorem submonoidInProof_29 {γ : FlipCondition e.s.N e.W} {h h'} (u : h ∈ ChevalleyGroups.G e.H ⊤ ⊤) (u' : h' ∈ ChevalleyGroups.G e.H ⊤ ⊤)
    (t : h' * γ.map e.W.subtype = (p : e.K) ^ N • h) : submonoidInProof_4 e N γ := fun F _ _ f => by
  have i : Function.Injective f := (injective_iff_map_eq_zero _).2 fun w z => vEqZero_14 κ.pW fun n =>
    (ValuationRing.dvd_total _ w).resolve_right fun s => by simpa [z, mvPolynomialIsHomogeneous.ne_zero] using map_dvd f s
  have s := congrArg (fun M => (h'⁻¹ * M).map (IsFractionRing.lift i : e.K →+* F)) t
  simp only [← mul_assoc, (κ.dotProductInProof u').2.1, one_mul, mul_smul_comm] at s
  refine ⟨_, supLeMaxBoundMem (IsFractionRing.lift i) starIdentity (fun _ _ => trivial) (mul_mem (κ.dotProductInProof u').2.2 u), Matrix.ext fun a b => ?_⟩
  exact (IsFractionRing.lift_algebraMap i _).symm.trans ((congrFun₂ s a b).trans
    (by rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]; rfl))
variable (leRflUnit : IsLocalRingSubalgebraCondition e)
include leRflUnit
theorem submonoidInProof_13 (u : 𝔞.b ∈ ChevalleyGroups.G e.H ⊤ ⊤) : submonoidInProof_4 e N 𝔞.Γ ∧ submonoidInProof_4 e 1 𝔞.G := by
  obtain ⟨_, _, γ, w, w', t, -, ⟨g₀, α, α', β, β', rfl, h, -, -, s, -, s'⟩, -⟩ := 𝔞.ok
  have n : ∀ k : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W), DerivationSubmoduleDiagonalCondition e.H ⊤ k ∧ k.map constantCoeff = 1 → submonoidInProof_4 e 0 k := fun k h => submonoidInProof_20 (κ.mapDomainEqDegree C) (leRflUnit _ C k h.1
    fun i j z => not_isUnit_zero (congrFun₂ (show (k - 1).map constantCoeff = 0 from (constantCoeff.mapMatrix.map_sub k 1).trans
      (sub_eq_zero.2 (h.2.trans (map_one _).symm))) i j ▸ z.map constantCoeff : IsUnit ((0 : FlipCondition e.s.N e.W) i j)))
  have b := h β (by simp)
  have g : submonoidInProof_4 e 0 g₀ := fun F _ _ f => by
    obtain ⟨g, m, q⟩ := κ.submonoidInProof_29 (N := 1) w.1 (mul_mem u (subalgebraMembership_2 w.1)) (w.2.2.trans (by rw [pow_one])) F f
    obtain ⟨g', m', q'⟩ := submonoidDerivationSubmodule (e := e) F f
    rw [Matrix.map_mul, q', smul_mul_assoc] at q
    exact ⟨_, κ.hMemSubalgebra f m' (smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)) q ▸ m), by rw [pow_zero, one_smul]⟩
  rw [s, s', ← evalIff_3 (analyticAtGtDet b.1)]
  exact ⟨zero_add N ▸ submonoidInProof_12 (n β' (h β' (by simp))) (submonoidInProof_16 (κ.submonoidInProof_29 w.1 w'.1 t) C), submonoidInProof_12 submonoidDerivationSubmodule (submonoidInProof_12 (submonoidInProof_12
    (submonoidInProof_16 (n _ ⟨isAlgebraicValuation b.1, by rw [evalIff_3 (analyticAtGtDet b.1), b.2, inv_one]⟩) _) (submonoidInProof_16 g C)) (n α (h α (by simp))))⟩
theorem subtypeMemSubalgebra {u v : FlipCondition e.s.N e.w.V} (a : DerivationSubmoduleDiagonalCondition e.H ⊤ u) (b : DerivationSubmoduleDiagonalCondition e.H ⊤ v) (c : ChevalleyGroups.ForAllDataStdCondition (maximalIdeal _) u v)
    (h : v.map e.w.V.subtype ∈ ChevalleyGroups.G e.H ⊤ ⊤) : u.map e.w.V.subtype ∈ ChevalleyGroups.G e.H ⊤ ⊤ := by
  rw [← nonsing_inv_mul_cancel_right v u (analyticAtGtDet b), Matrix.map_mul]
  refine mul_mem (supLeMaxBoundMem _ (κ.mapDomainEqDegree e.ι) (fun _ _ => trivial) (leRflUnit _ e.ι _ (addMemIsUnitNonsingInvIff a (isAlgebraicValuation b)) fun i j => ?_)) h
  rw [← mul_nonsing_inv v (analyticAtGtDet b), ← sub_mul, mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (c i l)
end submoduleSubmonoidEnd
theorem mulIdentity_704 (κ : submoduleSubmonoidEnd e) {g b h : FlipCondition e.s.N e.K} (u : g ∈ ChevalleyGroups.G e.H ⊤ ⊤) (N : ℕ) :
    e.matrixMvPolynomial_3 (g * b * (g.map e.σ)⁻¹) N (g * h) = g * e.matrixMvPolynomial_3 b N h := by
  induction N with
  | zero => rfl
  | succ N i => rw [Loc.matrixMvPolynomial_3, i, Matrix.map_mul, ← mul_assoc, mul_assoc _ _ (g.map _), (κ.dotProductInProof (subalgebraMembership_2 u)).2.1, mul_one, mul_assoc, Loc.matrixMvPolynomial_3]
theorem finrankIdentity_44 {a : EtaleCoordinates e.w 𝒞 e.s L} {x h k} (w : SubringSubmoduleCondition_2 a P x h k) (g) : SubringSubmoduleCondition_2 a (P.finrankIdentity g) x (g * h) k :=
  let ⟨E, o, t⟩ := w; ⟨E, o, show e.C g * P.E = _ by rw [t, mul_assoc, polynomialNatAbs _ g, Matrix.mul_assoc]⟩
theorem mvPolynomialIdentity_248 (κ : submoduleSubmonoidEnd e) (natIdealIdentity : SubalgebraSubtypeCondition (rfl : SubringFinrankIdentityCondition = subringInProof_10 _) e) (s : 𝔞.mvPolynomialInProof_2 P Q) {g} (u : g ∈ ChevalleyGroups.G e.H ⊤ ⊤) :
    ∃ 𝔟 : AdImpl r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.mvPolynomialInProof_2 (P.finrankIdentity g) (Q.finrankIdentity g) := by
  have w : ∀ h G, e.Wf ⊤ 𝔞.b h G → e.Wf ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (mulIdentity_704 κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, frameInProof P h 𝔞.b → frameInProof (P.finrankIdentity g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (natIdealIdentity.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (mulIdentity_704 κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, continuousLinearMapInProof, subgroupInProof_2, z, k, z', k', decayLog, liftExistsNatGe, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', finrankIdentity_5 t g, finrankIdentity_5 t' g, g1, g2, continuousLinearMapInProof, subgroupInProof_2, z, k, z', k', decayLog, liftExistsNatGe, ⟨T.1, finrankIdentity_44 T.2 g⟩,
    ⟨T'.1, (mulIdentity_704 κ u N).symm ▸ finrankIdentity_44 T'.2 g⟩, l⟩

end PureShimura.PadicFrobenius.X
