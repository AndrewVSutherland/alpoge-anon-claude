module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.Submodule
public import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory
open MvPolynomial WittVectorDegrees

section isAsymptotic_digitFiltration
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}
  {a a' b b' : WittVector p S}

structure CondSuccCondition (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : AnalyticAtCondition Φ 0 m b
  diff : AnalyticAtCondition Φ (-1) m (a - b)

theorem CondSuccCondition.left (hm : Monotone Φ.F) (h : CondSuccCondition Φ m a b) : AnalyticAtCondition Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem CondSuccCondition.intermediateFieldGt (h : CondSuccCondition Φ m a b) (h' : CondSuccCondition Φ m a' b') : CondSuccCondition Φ m (a - a') (b - b') :=
  ⟨by convert h.base.add h'.base.existsCharZeroIsAlgClosed using 1; abel,
    by convert h.diff.add h'.diff.existsCharZeroIsAlgClosed using 1; abel⟩

theorem CondSuccCondition.mul (hm : Monotone Φ.F) (h : CondSuccCondition Φ m a b) (h' : CondSuccCondition Φ m a' b') :
    CondSuccCondition Φ m (a * a') (b * b') :=
  ⟨(h.base.mul h'.base).of_eqImpl (by norm_num), by
    rw [show a * a' - b * b' = (a - b) * a' + b * (a' - b') by ring1]
    exact ((h.diff.mul (h'.left hm)).add (h.base.mul h'.diff)).of_eqImpl (by norm_num)⟩

theorem CondSuccCondition.pow (hm : Monotone Φ.F) (h : CondSuccCondition Φ m a b) (e : ℕ) : CondSuccCondition Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using AnalyticAtCondition.ackMembership, by simpa using AnalyticAtCondition.aevalIff⟩
  | succ e ih => simpa only [pow_succ] using ih.mul hm h

end isAsymptotic_digitFiltration

def evalIffAeval (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def differentiableOnIdentity : Fin 2 → Fin 7 := ![0, 1]

theorem parNeZero (v k : Fin 3) : evalIffAeval v k ≠ 6 := by revert v k; decide

theorem revertAckMembershipNe (k : Fin 2) : differentiableOnIdentity k ≠ 6 := by revert k; decide

theorem ackMembershipMembership (v k : Fin 3) : evalIffAeval v k ∈ ackMembership := by revert v k; decide

theorem ackMembershipMembership_2 (k : Fin 2) : differentiableOnIdentity k ∈ ackMembership := by revert k; decide

theorem nIdentity_31 {n : ℕ} {l : Fin 7} (h : l ≠ 6) : depInProof_17 n l = n := by simp [depInProof_17, h]

theorem addBound_93 (m : ℕ) (l : Fin 7) : depInProof_17 (m + 1) l ≤ m + 1 := by unfold depInProof_17; split_ifs <;> omega

theorem nIdentityEq_2 (n : ℕ) (v k : Fin 3) : depInProof 3 n k = depInProof_17 n (evalIffAeval v k) :=
  (nIdentity_31 (parNeZero v k)).symm

theorem nIdentityEq (n : ℕ) (k : Fin 2) : depInProof 2 n k = depInProof_17 n (differentiableOnIdentity k) := (nIdentity_31 (revertAckMembershipNe k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def singleInProof (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (evalIffAeval v i)) (differentiableOnIdentity k)

private theorem sigIdentity_12 (z : Fin 3 → A) (i : Fin 3) : sig v e z (evalIffAeval v i) = z i := by
  fin_cases v <;> fin_cases i <;> rfl

theorem sigIdentity (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (differentiableOnIdentity k)) = sig v e (fun i => f (z i)) (differentiableOnIdentity k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, differentiableOnIdentity]

theorem singleIdentity_83 (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) :
    f (singleInProof v e w k) = singleInProof v e (fun l => f (w l)) k := sigIdentity v e f _ k

theorem singleEqSig (z : Fin 3 → A) (k : Fin 2) : singleInProof v e (sig v e z) k = sig v e z (differentiableOnIdentity k) := by
  simp only [singleInProof, sigIdentity_12]

end ring

section linearMapIff
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ} (v : Fin 3)
  (e : ℕ)

theorem sigInProof_3 (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, AnalyticAtCondition Φ 1 m (z i))
    (k : Fin 2) : AnalyticAtCondition Φ (e + 1 : ℕ) m (sig v e z (differentiableOnIdentity k)) := by
  have h0 : AnalyticAtCondition Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : AnalyticAtCondition Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).of_eqImpl (by simp)
  have h2 : AnalyticAtCondition Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]; exact h1.add h0.existsCharZeroIsAlgClosed
  fin_cases v <;> fin_cases k <;> first | exact h0 | exact h1 | exact h2

theorem sigInProof_4 (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S}
    (hz : ∀ i, CondSuccCondition Φ m (z i) (z' i)) (k : Fin 2) :
    CondSuccCondition Φ m (sig v e z (differentiableOnIdentity k)) (sig v e z' (differentiableOnIdentity k)) := by
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  fin_cases v <;> fin_cases k <;> first | exact hz 0 | exact h1 | exact h1.intermediateFieldGt (hz 0)

end linearMapIff

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def subringMembership : Pt p (Fin 2) (idealMvPowerSeries K (depInProof_17 (m + 1))) :=
  fun k => aevalIdentity p (depInProof_17 (m + 1)) K (differentiableOnIdentity k) - singleInProof v e (aevalIdentity p (depInProof_17 (m + 1)) K) k

variable (K m) in
def fIff : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] idealMvPowerSeries K (depInProof_17 (m + 1)) := rename (elimInrDep_2 (evalIffAeval v) (nIdentityEq_2 (m + 1) v))

theorem fIffEqSingle (Q : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    fIff K m v (ev K _ (sigInProof p K m v e) Q) = ev K _ (singleInProof v e (aevalIdentity p (depInProof_17 (m + 1)) K)) Q := by
  refine (subfieldIdentity _ _ Q).trans (congrArg (ev K _ · Q) (funext fun k => ?_))
  have hk : sigInProof p K m v e k = sig v e (aevalIdentity p (depInProof 3 (m + 1)) K) (differentiableOnIdentity k) := by fin_cases k <;> rfl
  rw [Pt.map, hk, sigIdentity]
  exact congrArg (sig v e · (differentiableOnIdentity k)) (funext (wittVectorEqAevalIdentity (nIdentityEq_2 (m + 1) v)))

theorem univGt {l : Fin 7} (hl : l ≠ 6) :
    AnalyticAtCondition (depInProof_4 p (depInProof_17 (m + 1)) K (m + 1) Finset.univ) 1 m (aevalIdentity p (depInProof_17 (m + 1)) K l) := by
  simpa [nIdentity_31 hl] using depMembership_3 (p := p) (K := K) (dep := depInProof_17 (m + 1)) (n := m + 1)
    Finset.univ l m

theorem depUniv_3 (k : Fin 2) : AnalyticAtCondition (depInProof_4 p (depInProof_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (singleInProof v e (aevalIdentity p (depInProof_17 (m + 1)) K) k) :=
  sigInProof_3 v e monotoneDep (fun i => univGt (parNeZero v i)) k

theorem depUniv_2 (k : Fin 2) :
    AnalyticAtCondition (depInProof_4 p (depInProof_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (subringMembership p K m v e k) := by
  show AnalyticAtCondition _ _ m (aevalIdentity p (depInProof_17 (m + 1)) K (differentiableOnIdentity k) - singleInProof v e (aevalIdentity p (depInProof_17 (m + 1)) K) k)
  rw [sub_eq_add_neg]
  exact ((univGt (revertAckMembershipNe k)).mono monotoneDep (by omega)).add (depUniv_3 v e k).existsCharZeroIsAlgClosed

theorem depAckMembership_2 (y : Pt p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ ackMembership) :
    CondSuccCondition (depInProof_10 (depInProof_17 (m + 1)) K (m + 1) ackMembership y) m (aevalIdentity p (depInProof_17 (m + 1)) K l)
      (Pt.map (C : K →+* idealMvPowerSeries K (depInProof_17 (m + 1))) y l) where
  base j _ := by simpa [Pt.map] using algebraMapMemDep_2 y ((y l).coeff j)
  diff := by
    have hd : depInProof_17 (m + 1) l = m + 1 := nIdentity_31 hl
    simpa [hl', hd] using depMembership_9 (dep := depInProof_17 (m + 1)) (n := m + 1) ackMembership y l (m := m)
      (by rw [hd]; omega)

theorem depAckMembership (z : Fin 3 → ℤ) (k : Fin 2) :
    AnalyticAtCondition (depInProof_10 (depInProof_17 (m + 1)) K (m + 1) ackMembership (wittVector_2 p K (sig v e z))) (-1) m (subringMembership p K m v e k) := by
  have h := (depAckMembership_2 (m := m) (wittVector_2 p K (sig v e z)) (revertAckMembershipNe k) (ackMembershipMembership_2 k)).intermediateFieldGt
    (sigInProof_4 v e (monotoneDep_2 _) (fun i => depAckMembership_2 (m := m) _ (parNeZero v i) (ackMembershipMembership v i)) k)
  have h0 := sigIdentity v e (Int.castRingHom (WittVector p (idealMvPowerSeries K (depInProof_17 (m + 1))))) z k
  simp only [Pt.wittVectorIdentity_4, wittVector_2, sigIdentity_12, eq_intCast] at h h0
  simp only [h0, sub_self] at h
  have hd := h.diff
  rwa [sub_zero] at hd

theorem aevalIdentityEqSupport (P : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    ev K _ (fun k => aevalIdentity p (depInProof_17 (m + 1)) K (differentiableOnIdentity k)) P = ∑ I ∈ (isRelPrimeBind p _ K P).support,
      fIff K m v (ev K _ (sigInProof p K m v e) (D p K I P)) * ev K _ (subringMembership p K m v e) (monomial I 1) := by
  rw [show (fun k => aevalIdentity p (depInProof_17 (m + 1)) K (differentiableOnIdentity k)) = singleInProof v e (aevalIdentity p _ K) + subringMembership p K m v e from
    funext fun k => (add_sub_cancel _ _).symm, aevalIdentity_10 _ _ P subset_rfl]
  simp only [fIffEqSingle]

theorem fIffMemSubmoduleDep {P : idealMvPowerSeries K (depInProof 2 (m + 1))} {δ : ℝ} (hδ : P ∈ submoduleDep p _ K 1 δ)
    (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    fIff K m v (ev K _ (sigInProof p K m v e) (D p K I P)) * ev K _ (subringMembership p K m v e) (monomial I 1) ∈
      submoduleDep p (depInProof_17 (m + 1)) K 1 ((e + 1) * δ) := by
  have hI : (monomial I 1 : idealMvPowerSeries K (depInProof 2 (m + 1))) ∈ submoduleDep p _ K 1 (asIdealEqP p 1 I) :=
    depIffSupport.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  rw [fIffEqSingle]
  convert mulMemDep (depMemSubmoduleDep (addBound_93 m) (depUniv_3 v e) (depMembership I hδ))
    (depMemSubmoduleDep (addBound_93 m) (depUniv_2 v e) hI) using 2
  push_cast; ring1

theorem subringMembershipMemSubmoduleDep (z : Fin 3 → ℤ) {θ : ℝ} {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} (hI : θ < asIdealEqP p 1 I) :
    ev K _ (subringMembership p K m v e) (monomial I 1) ∈ submoduleDep_4 _ K (wittVector_2 p K (sig v e z)) (valuationLtOne_2 ackMembership) θ :=
  qMemSubmoduleDep_2 (depMemSubmoduleDep_5 (addBound_93 m) (depAckMembership v e z) I) hI

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory
