import LeanVerify.Invariants
namespace LeanVerify
theorem auditcert_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : auditcert_kitMint st amt val = none := by
  simp [auditcert_kitMint, hLock]

theorem auditcert_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * auditcert_kitUnitCostWei) : auditcert_kitMint st amt val = none := by
  unfold auditcert_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem auditcert_kit_zero_owner_rejected (st : ContractState) :
    auditcert_kitAcceptOwner st 0 = none := by
  simp [auditcert_kitAcceptOwner]
end LeanVerify
