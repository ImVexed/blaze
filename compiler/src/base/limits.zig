//! What a build script may do at once. The driver and the programs that a script starts both read it.

/// How many commands may run beside each other. It is the same on every machine: a script reads it, and then its record
/// holds on all of them. A run may have 16 processes, and a command such as one of libtool's takes three.
pub const jobs = 4;
