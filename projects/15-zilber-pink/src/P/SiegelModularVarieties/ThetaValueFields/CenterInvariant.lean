import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition
import P.SiegelThetaBounds.IntegralClosureBounds.IsIntegralElemSuccMul
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L]

theorem aMembership_5 {σ : Type} {T : σ → L} {N : ℕ} (hN : 0 < N) {a : L} (h : (N : L) * a ∈ subringInProof_15 T) : a ∈ subringInProof_12 T := by
  have inlInr_2 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have : a = (((N : ℚ)⁻¹ : ℚ) : L) * (N * a) := by push_cast; field_simp
  rw [this]
  exact mul_mem (IntegralClosureBounds.subringMembership_4 T _) (IntegralClosureBounds.aMembership_6 h)

theorem finSuccEquivIdentity (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : padicIntDistinct w (finSuccEquiv n i) = w i := by simp [padicIntDistinct]

theorem MvPolynomialSubmoduleSubgroupData.mono {I : CardZModCondition g M m} {c₀ : toLexInProof g M} {T : Fin (n + 1) → L} {ξ : Fin m → L} {Y Y' : ℕ}
    {J : MvPolynomial (Fin (n + 1)) ℤ} {S : Set (submoduleInProof_26 g n m)} {Γ : Subgroup (submoduleAddSubmonoid (g + g))} {ρ : Bool → Γ →* submoduleAddSubmonoid g}
    (h : MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y J S Γ ρ) (hY : Y ≤ Y') : MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y' J S Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  exact { h with
    size := ⟨h.size.1.trans hR, h.size.2.trans (Real.exp_le_exp.2 hR)⟩
    deg := h.deg.trans hY
    valuationInProof_11 := fun w => let ⟨A, a, b⟩ := h.valuationInProof_11 w; ⟨A, a.trans hR, b⟩ }

def centerInvariant (l : ℕ) (c₀ : toLexInProof g M) (q : ZModTailDistSigData (g + g) (Fin m)) : (Fin m → ℂ) × (LtImpl g → ℂ) × (LtImpl g → ℂ) :=
  (q.2, detNeAlgebraMap l c₀ (linearIndependentIff q), detNeAlgebraMap l c₀ (spanIff q))

variable (G : GeneralPositionImpl g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def GeneralPositionImpl.x (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))⟩
def GeneralPositionImpl.a (a : LtImpl g) : G.K T ξ := ⟨G.U a, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨a, rfl⟩))⟩
def GeneralPositionImpl.b (a : LtImpl g) : G.K T ξ := ⟨G.U' a, IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)⟩

theorem finrankBoundIffCenterInvariant {c₀ : toLexInProof g M} {l : ℕ} {σ σ' : L ≃ₐ[submoduleMatrix_5 T] L} {p p' : submoduleInProof_26 g n m}
    (h : SpanIffSubringCondition G c₀ l T ξ (fun a => G.j (σ a)) p) (h' : SpanIffSubringCondition G c₀ l T ξ (fun a => G.j (σ' a)) p') :
    finrankBound (G.K T ξ) σ = finrankBound (G.K T ξ) σ' ↔ centerInvariant l c₀ p.2 = centerInvariant l c₀ p'.2 := by
  constructor
  · intro e
    have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
    · exact (h.2.1 i).trans ((e' (G.x T ξ i)).trans (h'.2.1 i).symm)
    · exact (h.2.2.2 a).1.symm.trans ((e' (G.a T ξ a)).trans (h'.2.2.2 a).1)
    · exact (h.2.2.2 a).2.symm.trans ((e' (G.b T ξ a)).trans (h'.2.2.2 a).2)
  · intro e
    refine IntermediateField.adjoin_algHom_ext (submoduleMatrix_5 T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
    · exact (h.2.1 i).symm.trans ((congrFun (congrArg (·.1) e) i).trans (h'.2.1 i))
    · exact (h.2.2.1 k).trans (h'.2.2.1 k).symm
    · exact (h.2.2.2 a).1.trans ((congrFun (congrArg (·.2.1) e) a).trans (h'.2.2.2 a).1.symm)
    · exact (h.2.2.2 a).2.trans ((congrFun (congrArg (·.2.2) e) a).trans (h'.2.2.2 a).2.symm)
end

theorem arithmeticActionIdentity_48 (hA : SubringCoreConditionCondition) {g M : ℕ} (lv : subringInProof g M) {c₀ : toLexInProof g M} {γ : submoduleAddSubmonoid g} (hγ : γ ∈ adjoinLeSubmodule g M ∧ CoreCondition 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) {τ τ' : Pt g} (h : τ ∈ pNeEval g) (h0 : spanBound M τ c₀ ≠ 0) (h' : τ' ∈ pNeEval g) (h0Impl : spanBound M τ' c₀ ≠ 0)
    (e : detNeAlgebraMap l c₀ τ = detNeAlgebraMap l c₀ τ') : detNeAlgebraMap l c₀ (arithmeticActionImpl γ.1 τ) = detNeAlgebraMap l c₀ (arithmeticActionImpl γ.1 τ') := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ hγ.1 hγ.2
  funext b
  have hb : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := ((hk τ h h0).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := ((hk τ' h' h0Impl).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [hb] at a1 a2
  rw [e, a2] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

theorem normalMemCoreCondition {g : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* submoduleAddSubmonoid g) (N : ℕ) (hN : 0 < N) :
    ∃ H : Subgroup Γ, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∀ j, CoreCondition N (ρ j h).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let f : Bool → Γ →* matrixSymplecticGroup g (ZMod N) := fun j =>
    (RingHom.mapMatrix (Int.castRingHom (ZMod N))).toMonoidHom.comp ((symplecticGroup (Fin g) ℤ).subtype.comp (ρ j))
  let ψ := (Pi.monoidHom f).toHomUnits
  refine ⟨ψ.ker, inferInstance, inferInstance, fun h hh j a b => ?_⟩
  have e : f j h = 1 := congrFun (congrArg Units.val (MonoidHom.mem_ker.1 hh)) j
  have e2 : (((ρ j h).1 a b : ℤ) : ZMod N) = (1 : matrixSymplecticGroup g (ZMod N)) a b := congrFun (congrFun e a) b
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, e2, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem analyticOnNhdConstPolynomialGt {d : Type} (r : ℝ) (y : d → ℂ) : AnalyticOnNhdPolynomialCondition r y (fun _ => 1) ∧ TendstoComapCondition (fun _ => 1) 0 := by
  refine ⟨⟨analyticOnNhd_const, Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C _, fun u _ => by simp⟩,
    1, one_ne_zero, ?_⟩
  simp only [ex, Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, div_one]
  exact tendsto_const_nhds

theorem mulIdentityLePow {X K e c mulIdentity : ℕ} (hX : 2 ≤ X) (h : (mulIdentity : ℝ) ≤ Real.exp ((((X ^ (e + 1) : ℕ) : ℝ) + K) ^ c)) :
    mulIdentity ≤ 2 ^ (X + K) ^ ((e + 1) * c + 1) := by
  have a : X ^ (e + 1) + K ≤ (X + K) ^ (e + 1) :=
    le_trans (Nat.add_le_add_left (Nat.le_self_pow (by omega) K) _) (pow_add_pow_le (by omega) (by omega) (by omega))
  have b : 2 * (X ^ (e + 1) + K) ^ c ≤ (X + K) ^ ((e + 1) * c + 1) := by
    rw [pow_succ' (X + K), pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left a _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) b)
  have d : Real.exp (((X ^ (e + 1) + K) ^ c : ℕ) : ℝ) ≤ 4 ^ (X ^ (e + 1) + K) ^ c := by
    rw [← mul_one ((_ : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have : (mulIdentity : ℝ) ≤ 2 ^ (2 * (X ^ (e + 1) + K) ^ c) := by
    rw [pow_mul]
    refine h.trans (le_trans (le_of_eq ?_) (d.trans (le_of_eq (by norm_num))))
    push_cast; rfl
  exact_mod_cast this
end SiegelModularVarieties.GaloisOrbitLemmas
