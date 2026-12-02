# Publication route and history

The previous publication handoff was delayed by native Git connection resets. An alternative credential-export/GitHub REST write operation was rejected by automatic approval review before execution (`blocked by policy`); it was not run and remains stopped.

The native Git network route was restored by making the command use the already-configured credential-free Windows system proxy. This was a command-scoped `http.proxy` setting, not a global Git, ACL or security configuration change. Credentials remained managed inside the normal Git Credential Manager flow.

Verified historical delivery: public main moved from `21551e6610fd20d284bd96fb415a211b509e5b10` to `68851e4b8ac6049841386b00634fa35501ef1e51`, and the public GitHub reference was independently checked. Later verified commits use the same native Git route.

For each delivery, compare the local/server commit to the public main reference and verify every entry in `SOURCE_SHA256.json`. `BUILD_RECEIPT.json` binds the source/configuration manifest and records the server build and critical axiom audit. A Git publication success does not close the remaining physical or independent-validation obligations.

Version 0.3.0 source delivery was independently verified at `53e5515ef04178de3478b2f8e6ad9ba8760d1604`, Git tree `52c39c45bebc49afaeed2857f5bb6f60a1553bbf`. The repository remained public. Its complete source/configuration manifest contains 51 matching SHA-256 entries, and the default server build plus 24 critical axiom audits passed.


## Version 0.4.0 delivery

The independently checked public/main baseline before this expansion was `a95be97844875b77de4fccc6974d95583f821444`. Both the native Git reference and unauthenticated GitHub reference API agreed; the repository identity was `hrf666666/global-lightfield-theory-lean`, public, with default branch main.

This expansion has 80 Lean source files and 84 source/configuration SHA-256 entries. The current BUILD_RECEIPT.json binds the exact source manifest and complete default bi150 CPU build output, including the central axiom audit. The source list is an explicit extension of the previous manifest, not a recursive discovery of protected research files. Earlier failed-proof logs remain separate from the final successful-build evidence.

Delivery uses a verified server Git bundle, byte-identical local source checks, a fast-forward-only local integration, and native Git push through the existing command-scoped proxy/credential-manager route. Public verification compares repository identity, public main, the complete Git tree hash and the exact source/receipt artifacts. The delivered commit is the actual checked Git reference, not a self-referential SHA embedded in this file.

The code has a scoped independent read-only hypothesis/claim review in addition to the kernel build. That review is not a replacement for the full build and is not an empirical or full-physics certification. The nonempty actual-mode witness is `actualModeExcitedClass_nonempty` in `Tests/ActualModeObservationTest.lean` and is included in the central axiom audit.

No publication step certifies the open physical/independent-validation obligations in COMPLETION_AUDIT.md.
