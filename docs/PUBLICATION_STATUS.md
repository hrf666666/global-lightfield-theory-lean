# Publication route and history

The previous publication handoff was delayed by native Git connection resets. An alternative credential-export/GitHub REST write operation was rejected by automatic approval review before execution (`blocked by policy`); it was not run and remains stopped.

The native Git network route was restored by making the command use the already-configured credential-free Windows system proxy. This was a command-scoped `http.proxy` setting, not a global Git, ACL or security configuration change. Credentials remained managed inside the normal Git Credential Manager flow.

Verified historical delivery: public main moved from `21551e6610fd20d284bd96fb415a211b509e5b10` to `68851e4b8ac6049841386b00634fa35501ef1e51`, and the public GitHub reference was independently checked. Later verified commits use the same native Git route.

For each delivery, compare the local/server commit to the public main reference and verify every entry in `SOURCE_SHA256.json`. `BUILD_RECEIPT.json` binds the source/configuration manifest and records the server build and critical axiom audit. A Git publication success does not close the remaining physical or independent-validation obligations.

Version 0.3.0 source delivery was independently verified at `53e5515ef04178de3478b2f8e6ad9ba8760d1604`, Git tree `52c39c45bebc49afaeed2857f5bb6f60a1553bbf`. The repository remained public. Its complete source/configuration manifest contains 51 matching SHA-256 entries, and the default server build plus 24 critical axiom audits passed.
