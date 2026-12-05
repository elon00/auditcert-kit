import LeanVerify.Correctness
namespace LeanVerify
def auditcert_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (auditcert_kitMint auditcert_kitInit 2 (2 * auditcert_kitUnitCostWei)).isSome = true := by decide
example : auditcert_kitMint { auditcert_kitInit with locked := 2 } 1 auditcert_kitUnitCostWei = none := by decide
example : auditcert_kitAcceptOwner auditcert_kitInit 0 = none := by decide
end LeanVerify
